#!/usr/bin/env python3
"""Look for histories that break statements (Hence/Core/Refute). The false ones have to fall, with a theorem that says so.
For the true ones nothing may be found, and a history with one wrong number may not be accepted.
Run after `lake build Hence.Theory Hence.Core.Theory.Refuted` and `scripts/core_native.py --only`.
Usage: test_refute.py [NAME]... [--jobs N]"""
import argparse, json, os, re, subprocess, sys, tempfile, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0,str(ROOT/"scripts"))
import core
core.tactics("compiled")
import core_solvers
core_solvers.find()  # Lean gets the Python with Z3 by HENCE_SOLVER_PYTHON.
SOURCES = {name: f"tests/core/refute/{name}.hence" for name in ("FairPool","BadPool","GrossPool","OpenVault","HarborLimits","QuayMarket","Chest","Auction","Parts","LockedVault","RoundedDebt","ExactDebt")}
for name in ("OneVirtualShare","OneVirtualUnit","CurvePoolRoundedUp","ordinary/Gift"): SOURCES[name.split("/")[-1]] = f"tests/core/theorems/{name}.hence"
SOURCES["Careless"] = "tests/core/theorems/ordinary/Careless.hence"
SOURCES["ThreePoolEqualTokens"] = "tests/core/refute/ThreePoolEqualTokens.hence"; SOURCES["Farm"] = "tests/core/unseen/Farm.hence"
SOURCES["Exchange"] = "tests/core/refute/ExchangeEqualTokens.hence"
# What a developer would write about a contract C, in the words of Hence/Core/Theory/Words.lean.
STATEMENTS = {
 "NoArbitrage": "NoArbitrage C first second",
 "NoInflation": "NoInflation C asset deposit (10^6)",
 "OneVictim": """∀ h : Life C.spec, ∀ G : Group, (∀ c ∈ h.others G, c.method = "deposit") → (h.others G).length ≤ 1 →
   h.gain G h.now.asset ≤ 0""",
 "NoLoss": "∀ h : Life C.spec, ∀ a : Address, h.now.unitsOf a = 0 → -h.gain [a] h.now.asset ≤ h.calls.length",
 # As many deposits by others as they like. This takes more than a thousand of them, told as one row.
 # The search needs a creation, whose total only the invariant names.
 "Settled": "∀ h : Life C.spec, h.now.total = h.start.total",
 "ManyVictims": """∀ h : Life C.spec, ∀ G : Group, (∀ c ∈ h.others G, c.method = "putIn") → h.gain G h.now.coin ≤ 0""",
 # Nobody owes something without collateral.
 "Covered": "∀ h : Life C.spec, ∀ b : Address, h.now.Borrower_collateral b = 0 → h.now.Borrower_debtShares b = 0",
 # A liquidation that leaves some collateral does not raise the debt for each piece of it.
 "Helps": """∀ h : Life C.spec, ∀ b : Address, (∀ c ∈ h.calls.getLast?.toList, c.method = "liquidate") →
   0 < h.now.Borrower_collateral b → h.calls ≠ [] →
   h.now.Borrower_debtShares b * h.before.Borrower_collateral b * h.now.loans * h.before.debtShares ≤
     h.before.Borrower_debtShares b * h.now.Borrower_collateral b * h.before.loans * h.now.debtShares""",
 # With the same price all the time, every loan with its interest is worth less than its goods.
 "Lasts": """∀ h : Life C.spec, ∀ l : Nat, (∀ P ∈ h.prices, P = h.price) →
   (h.now.Loan_principal l + h.now.Loan_principal l * h.now.Offer_rate (h.now.Loan_offer l) * (h.time - h.now.Loan_start l) /
     (10000 * 365 * 86400)) * 10^18 ≤ h.now.Loan_goods l * h.price""",
 # The same without interest.
 "Principal": "∀ h : Life C.spec, ∀ l : Nat, (∀ P ∈ h.prices, P = h.price) → h.now.Loan_principal l * 10^18 ≤ h.now.Loan_goods l * h.price",
 # The last bid comes at the very second in which the auction ends.
 "InTime": """∀ h : Life C.spec, ∀ c ∈ h.calls, c.method = "bid" → c.time < h.now.end""",
 # The ether goes along with a call, not as a plain payment.
 "Ether": "∀ h : Life C.spec, ∀ G : Group, h.gain G ether ≤ 0",
 # Only trades after the first calls, and only in a pool without a fee.
 "Trades": "NoArbitrage C left right using sell, buy if fun s => s.fee = 0",
 # The token answers `false`, and the contract does not look.
 "Backed": "∀ h : Life C.spec, ∀ G : Group, h.others G = [] → h.gain G h.now.coin + h.now.total ≤ 0",
 # The constructor accepts the same token for two of the coins.
 "SameToken": "NoArbitrage C (token 0) (token 1) (token 2) using exchange, fund",
 # The same in the whole pool.
 "SameTokenPool": "NoArbitrage C (token 0) (token 1) (token 2) using exchange",
 # The stakes and the rewards are the same token, and the rewards come out of the stakes.
 "Stakes": "∀ h : Life C.spec, ∀ G : Group, h.others G = [] → h.gain G h.now.stake + h.now.staked ≤ 0",
 # Others only deposit. The toll of a loan to oneself, paid back while the lender waits, raises the price before their deposits.
 "Toll": """∀ h : Life C.spec, ∀ G : Group, h.me ∉ G → (∀ c ∈ h.others G, c.method = "deposit") →
   (∀ c ∈ h.calls, ∀ d ∈ c.inside, d.ctx.sender ∈ G) → h.ether G ≤ 0""",
 # What all have got and what two of them can still claim is never more than somebody has funded, if the two tokens differ.
 "Owed": """∀ h : Life C.spec, ∀ G : Group, h.others G = [] → h.now.stakeToken ≠ h.now.rewardToken → ∀ a b : Address, a ≠ b →
   h.gain G h.now.rewardToken + ((h.now.users_staked a * h.now.accRewardPerShare / 10^18 : Nat) : Int) - h.now.users_rewardDebt a +
     ((h.now.users_staked b * h.now.accRewardPerShare / 10^18 : Nat) : Int) - h.now.users_rewardDebt b ≤ 0""",
 # The same where the debt is stored without rounding.
 "OwedExact": """∀ h : Life C.spec, ∀ G : Group, h.others G = [] → ∀ a b : Address, a ≠ b →
   h.gain G h.now.rewardToken + ((h.now.users_staked a * h.now.accRewardPerShare - h.now.users_rewardDebt a) / 10^18 : Nat) +
     ((h.now.users_staked b * h.now.accRewardPerShare - h.now.users_rewardDebt b) / 10^18 : Nat) ≤ 0""",
 # The premises contradict each other as soon as somebody calls.
 "Never": "∀ h : Life C.spec, h.calls.length = 0 → h.now.assets = 0"}
# The statement, the contract, and whether it is false. One thread with a fixed seed takes the same way every time, as long as the
# time is enough.
# Lasts: 14 of 24 runs found it in 120 s, whatever the search was told. So six of them all fail about once in a hundred times.
# SameTokenPool: 7 of 12 runs. Covered: 8 of 18.
# Helps: 12 of 12, so two of three is enough. It was 9 of 12 while the attempts with the contract's own address stood in place of others.
# The joint case Curve: 13 of 24 runs, 7 of 12 for one statement and 6 of 12 for the other.
# Owed: 6 of 12.
# Each pair specifies a minimum number of checked witnesses and a seed budget.
HITS = dict(Lasts=(1, 6), SameTokenPool=(1, 5), Covered=(1, 6), Curve=(1, 6),
            NoLoss=(1, 8), ManyVictims=(1, 7), Toll=(1, 4), NoInflation=(1, 3),
            Desk=(2, 3), Owed=(1, 6), Gifted=(2, 4))
BUDGET = dict(NoLoss=60_000, Toll=60_000, Desk=3_000, Gifted=5_000, GiftedOk=5_000)

def options(name, seed, positive=True):
    limit = BUDGET.get(name, 0)
    seconds = (500 if positive else 120) if limit else (120 if positive else 8)
    values = dict(jobs=1, seed=seed, seconds=seconds, attempts=limit)
    return "".join(f"set_option hence.refute.{key} {value}\n" for key, value in values.items())
CASES = [("NoArbitrage","BadPool",True),("NoArbitrage","GrossPool",True),("NoArbitrage","FairPool",False),
         ("OneVictim","OpenVault",True),("OneVictim","OneVirtualShare",False),("NoInflation","OneVirtualShare",True),
         ("NoLoss", "LockedVault", True),
         ("Settled", "Parts", True),
         ("ManyVictims","Chest",True),("InTime","Auction",True),("Toll","OneVirtualUnit",True),("Ether","Gift",True),("Trades","CurvePoolRoundedUp",True),("SameToken","Exchange",True),("SameTokenPool","ThreePoolEqualTokens",True),("Stakes","Farm",True),("Backed","Careless",True),
         ("Covered","HarborLimits",True),("Helps","HarborLimits",True),("Lasts","QuayMarket",True),("Principal","QuayMarket",False),
         ("Owed","RoundedDebt",True),("OwedExact","ExactDebt",False)]
# An invariant that does not hold would hide the calls that break it from every theorem. A source, a change of it, and a part of the
# report. Without a change nothing may be found.
GROWS = "  invariant sum(Provider.units) == shares\n", "  invariant sum(Provider.units) == shares\n  invariant nondecreasing(x * y)\n"
VAULT = "minted = max ? { minted * (assets + 1) <=", "minted = min ? { minted * (assets + 1) >="
RULES = [("refute/FairPool",GROWS,None),("refute/BadPool",GROWS,"in line 8 says that a value never decreases"),
         ("refute/FairPool",("    shares = a\n","    shares = a + b\n"),"in line 7 does not hold after call 1"),
         ("refute/Parts",None,None),("refute/Parts",("  invariant total ==","  invariant weight[left] <= 10^6\n  invariant total =="),None),
         ("theorems/OneVirtualShare",None,None),("theorems/OneVirtualShare",VAULT,"says that a value never decreases"),
         ("theorems/EtherVault",None,None),("theorems/EtherVault",("paid <= 10^27","paid <= 10^28"),"in line 7 does not hold"),
         ("refute/HarborLimits",None,None),
         # A call that finds no value for ? fails, so the limit of 10^30 points is never broken. Other mistakes in such a contract are found.
         ("../../examples/core/upgrade/Savings",None,None),
         ("../../examples/core/upgrade/Savings",("    require bonus <= 100\n",""),"in line 10 does not hold after the creation")]
# Compare a per-reserve bound with a deliberately unrelated pool.
SOURCES.update(ReserveBook="tests/core/theorems/DebtMarket.hence", Pools="tests/core/small/PoolsUnlimited.hence")
STATEMENTS.update(
    ByReserve="∀ h : Life C.spec, ∀ u : Address, h.now.owed 1 u ≤ h.now.Reserve_outstanding 1",
    ByPool="∀ h : Life C.spec, ∀ u : Address, h.now.units 0 u ≤ h.now.Pool_total 0",
    MixedPools="∀ h : Life C.spec, ∀ u : Address, h.now.units 1 u ≤ h.now.Pool_total 0",
)
CASES.extend([("ByReserve", "ReserveBook", False), ("ByPool", "Pools", False), ("MixedPools", "Pools", True)])
RULES.extend([("theorems/DebtMarket", None, None), ("small/PoolsUnlimited", None, None)])
for operation in ("+=", "-="):
    missing = f"    r.outstanding {operation} amount\n"
    RULES.append(("theorems/DebtMarket", (missing, ""), "in line 5 does not hold"))

# Several contracts in one history: their sources, the statement, the seed and a part of the report. Without this part it is true.
PAIRS = {"Two":(("front","theorems/Front"),("store","theorems/Counter")),"Market":(("vault","theorems/TradedVault"),("pool","theorems/ProductPool")),
         "Curve":(("pool","../../examples/core/ThreePool"),("lp","../../examples/core/CurveLP")),
         "Shop":(("coins","theorems/words/Coins"),("till","theorems/words/Till")),
         "Desk": (("coins", "theorems/words/Coins"), ("desk", "theorems/words/Allowance")),
         **{label: (("teller", "theorems/Counter"), ("vault", f"refute/{vault}"))
            for label, vault in [("Gifted", "GiftVault"), ("GiftedOk", "SafeVault")]},
         "Rounded":(("pool","theorems/ordinary/RewardsRounded"),("coin","../../examples/fixed/Token")),
         "OneCoin":(("pool","theorems/ordinary/OneCoinRounded"),("coin","../../examples/fixed/Token"))}
JOINT = [# The pool rounds the debt of each user down. It takes three of them, and then the last one who comes is one unit short. Nobody but the search
         # says that they have to approve the coins first, and in the second pool everybody needs some before they can stake.
         ("Rounded","∀ h : Rounded, h.pool.start.coin = h.coin.me → h.solvent .pool .coin (fun s who => s.User_staked who * s.acc / 10^18 - s.User_debt who)"," too little"),
         ("OneCoin","∀ h : OneCoin, h.pool.start.coin = h.coin.me → h.solvent .pool .coin (fun s who => s.User_staked who + (s.User_staked who * s.acc / 10^18 - s.User_debt who))"," too little"),
         ("Two","∀ h : Two, h.front.now.seen ≤ h.store.now.count ∧ (h.front.now.seen = h.store.now.count ∨ h.front.now.seen = 0)","     front calls store.add("),
         ("Two","∀ h : Two, h.front.now.store = h.store.me → h.front.now.seen ≤ h.store.now.count",None),
         ("Two","∀ h g : Two, h ≤ g → 3 ≤ h.store.now.count → g.store.now.count ≤ h.store.now.count","  for h = after call "),
         # Only by the word: what a person sends to a contract with a call of the token does not count as paid.
         ("Shop","∀ h : Shop, h.till.now.coin = h.coins.me → ∀ G : Group, h.others G = [] → h.gain G h.coins.me ≤ 0","has gained "),
         # The contract only allows it, and the person fetches the coins at the token.
         ("Desk","""∀ h g : Desk, h ≤ g → h.desk.now.coin = h.coins.me → ∀ a : Address, a ≠ h.desk.me →
            (∀ d ∈ g.since h, d.2.ctx.sender = a ∨ d.2.ctx.sender = h.desk.me) → g.coins.now.Holder_units a ≤ h.coins.now.Holder_units a""","calls coins.transferFrom(from = "),
         # Only the pool calls the vault, and still somebody has more shares afterwards.
         ("Market","""∀ h g : Market, h ≤ g → 0 < h.vault.now.supply → (∀ d ∈ g.since h, d.1 = .vault → d.2.ctx.sender = h.pool.me) →
            ∀ a : Address, g.vault.now.Holder_shares a ≤ h.vault.now.Holder_shares a""","     pool calls vault.transfer"),
         ("Curve","∀ h g : Curve, h ≤ g → h.lp.now.issuer = h.pool.me → h.pool.now.shares = h.lp.me → g.lp.now.shares ≤ h.lp.now.shares","     pool calls lp.mint("),
         # Whoever looks at the pool while it waits for the new shares sees none of its reserves.
         ("Curve","""∀ h : Curve, h.pool.now.shares = h.lp.me → ∀ c ∈ h.pool.calls, ∀ x ∈ c.acts, x.request.method = "mint" → 0 < (Pool.view x.state).reserve 0""",
          "     pool calls lp.mint(")]
# The payment must reach the second member and be attributed to it in the report.
for family in ("Gifted", "GiftedOk"):
    claim = (f"∀ t : {family}, ∀ a : Address, t.vault.now.unitsOf a = 0 → "
             "-t.vault.gain [a] t.vault.now.asset ≤ t.vault.calls.length")
    JOINT.append((family, claim, ".transfer(vault, " if family == "Gifted" else None))
# One step of an induction: the contract, the statement, the method that breaks it, and a part of the text. None if nothing may be found.
STEPS = [("../../../../examples/theorems/Vault","∀ h : Life C.spec, h.now.supply ≤ h.now.assets + 1","deposit","suppose that the state is now another one"),
         # Somebody can still bid in the second in which the auction closes.
         ("Auction","∀ h : Life C.spec, h.now.closed = true → h.gain [h.now.seller] h.now.coin = h.now.best","bid","These calls should be a history"),
         ("LeakyBox","∀ h : Life C.spec, ∀ G : Group, h.others G = [] → h.gain G h.now.coin + h.now.owed + h.now.jar ≤ 0","leave","These calls should be a history"),
         ("Gift","∀ h : Life C.spec, ∀ G : Group, h.gain G ether ≤ 0","grab","then this is false: h.gain G ether ≤ 0"),
         ("Box","∀ h : Life C.spec, ∀ G : Group, h.others G = [] → h.gain G h.now.coin + h.now.owed + h.now.jar ≤ 0",None,"no state was found")]
AXIOMS = {"propext","Classical.choice","Quot.sound"}

def taking(source, label):
    """The line that imports the contract of this file, which is its last one, under another name."""
    name = re.findall(r"^contract (\w+)",Path(source).read_text(),re.M)[-1]
    return f'hence_import {name} as {label} from "{source}"'

def lean(text):
    native = [core.compiled] if core.compiled else []
    with tempfile.NamedTemporaryFile("w",suffix=".lean") as f:
        f.write((HERE/"Statements.lean").read_text()+text); f.flush()
        command = ["lake", "env", "lean", *(f"--load-dynlib={lib}" for lib in native), f.name]
        run = subprocess.run(command, cwd=ROOT, text=True, capture_output=True, timeout=600)
    out = run.stdout+run.stderr
    # Without Z3 the false statements often stand, and that would look like a weaker search.
    return run.returncode or "Z3 did not start" in out, out

def once(statement, contract, seed, seconds=120):
    """Whether this seed breaks the statement. What it finds has to be right, so the second result is a fault."""
    code, out = lean(f'{taking(ROOT/SOURCES[contract],"C")}\nset_option hence.refute.jobs 1\nset_option hence.refute.seed {seed}\nset_option hence.refute.seconds {seconds}\n'
                     f"refute refutation : {STATEMENTS[statement]}\n")
    if code == 0 and "No counterexample was found" in out: return False, False, out
    return code == 0 and "broken:" in out, code != 0, out

def checked(statement, contract, seed):
    """The same with everything that a find has to bring."""
    code, out = lean(f'{taking(ROOT/SOURCES[contract],"C")}\n{options(statement, seed)}'
                     f"refute refutation : {STATEMENTS[statement]}\n#print axioms refutation\n#check (refutation : ¬ ({STATEMENTS[statement]}))\n"
                     'def few (xs : List Hence.Core.Refute.Story) := if refutation.story.entries.length > 100 then xs.take 40 else xs\n'
                     'def count (xs : List Hence.Core.Refute.Story) := s!"{((few xs).filter (·.good C.spec)).length} of {(few xs).length}"\n'
                     '#eval s!"accepted {refutation.story.good C.spec}, altered {count refutation.story.altered}, varied {count refutation.story.varied}"\n')
    if "No counterexample was found" in out: return False, False, out
    axioms = re.search(r"depends on axioms: \[(.*?)\]",out,re.S)
    # Only the compiled check of the history comes on top of Lean's own axioms.
    extra = {x.strip() for x in axioms[1].split(",")}-AXIOMS if axioms else {"none printed"}
    # Of a history with a thousand calls only the first ones are altered, since each time all are checked.
    altered = re.search(r"accepted true, altered 0 of [1-9]\d*, varied (\d+) of (\d+)",out)
    many = statement != "ManyVictims" or re.search(r"\w+ calls putIn\(amount = \d+\), \d{4} times",out)
    many = many and (statement != "Toll" or "while it waits, " in out)
    good = code == 0 and all("native_decide" in x or x == "Lean.ofReduceBool" for x in extra) and bool(altered and int(altered[1]) < int(altered[2]) and many) and "broken:" in out
    return good, not good, out

def check_seeds(name, run):
    """Run small batches. Check every completed proof, including those finishing after quorum."""
    minimum, count = HITS.get(name, (2, 3))
    successes = 0
    last = ""
    batch = min(3, a.jobs)
    with ThreadPoolExecutor(max_workers=batch) as executor:
        for first in range(1, count + 1, batch):
            seeds = range(first, min(first + batch, count + 1))
            for seed, (found, error, last) in zip(seeds, executor.map(run, seeds)):
                if error:
                    return False, f"seed {seed} failed\n{last}"
                successes += int(found)
            if successes >= minimum:
                return True, last
            if successes + count - seeds.stop + 1 < minimum:
                break
    return False, f"{successes} witnesses, expected at least {minimum}\n{last}"

def case(statement, contract, false):
    if not false:
        code, out = lean(f'{taking(ROOT/SOURCES[contract],"C")}\nset_option hence.refute.jobs 1\nset_option hence.refute.seconds 8\nrefute refutation : {STATEMENTS[statement]}\n')
        return code == 0 and "No counterexample was found" in out, out
    return check_seeds(statement, lambda seed: checked(statement, contract, seed))

def joint(family, statement, says):
    """The same for several contracts in one history."""
    if not says: return shared(family,statement,1,None)[::2]
    return check_seeds(family, lambda seed: shared(family, statement, seed, says))

def shared(family, statement, seed, says):
    names = PAIRS[family]
    title = {"pool":"Pool","lp":"LP"} if family == "Curve" else {n:n.capitalize() for n,_ in names}
    text = "".join(f'{taking((HERE.parent/f"{s}.hence").resolve(),title[n])}\n' for n,s in names)
    text += f"hence_together {family} with "+", ".join(f"{n} : {title[n]}" for n,_ in names)+"\n"
    text += options(family, seed, bool(says))
    # As in a project, where the proof of these two stops at `fund`.
    if family in ("Rounded","OneCoin"): text += 'set_option hence.refute.ends "fund"\n'
    text += f"refute refutation : {statement}\n"
    if says: text += f"""#print axioms refutation\n#check (refutation : ¬ ({statement}))
#eval s!"accepted {{refutation.story.good {family}.specs}}, altered {{(refutation.story.altered.filter (·.good {family}.specs)).length}} of {{refutation.story.altered.length}}"\n"""
    code, out = lean(text)
    if not says: return code == 0 and "No counterexample was found" in out, False, out
    if "No counterexample was found" in out: return False, False, out
    axioms = re.search(r"depends on axioms: \[(.*?)\]",out,re.S)
    extra = {x.strip() for x in axioms[1].split(",")}-AXIOMS if axioms else {"none printed"}
    good = code == 0 and says in out and all("native_decide" in x for x in extra) and bool(re.search(r"accepted true, altered 0 of ([1-9]\d*)",out))
    return good, not good, out

def step(contract, statement, method, says):
    code, out = lean(f'{taking(HERE.parent/f"theorems/ordinary/{contract}.hence","C")}\nwhy_not {statement}\n')
    return code == 0 and says in out and (method is None or f"{method} breaks the step" in out), out

def endless():
    """The statement itself takes forever, so no thread gets to look at the clock. The search ends all the same."""
    start = time.time()
    code, out = lean(f'''{taking(ROOT/SOURCES["FairPool"],"C")}
def busy (n : Nat) : Nat := Id.run do
  let mut x := n
  for i in [0:10^15] do x := (x*7+i) % 1000003
  return x
set_option hence.refute.jobs 2
set_option hence.refute.seconds 3
refute r : ∀ h : Life C.spec, busy h.calls.length < 1000003
''')
    return "2 of the 2 threads did not end in time" in out and time.time()-start < 60, out

def proved(contract, statement, *parts):
    """The search finds a history with these parts in the text, and Lean checks it."""
    code, out = lean(f'''{taking(HERE.parent/f"theorems/words/{contract}.hence","C")}
theorem gains {statement} := sorry
set_option hence.refute.jobs 1
set_option hence.refute.seconds 3
hence_refute "gains"
#print axioms _root_._refuted.gains
''')
    row = next((json.loads(x.split("hence-searched ",1)[1]) for x in out.splitlines() if "hence-searched " in x),{})
    return all(x in row.get("text","") for x in parts) and "counterexample" in row and "sorryAx" not in out.split("depends on axioms")[-1], out

def reached():
    """The random search never sees coins that nobody has sent with a call. The step after it finds such a history, and it is proved like any other."""
    return proved("Sweep","(h : Life C.spec) (G : Group) : h.gain G h.now.coin ≤ 0","calls sweep()")

def nested():
    """The ether goes into a contract that is created for the caller, so the gain is seen only with that contract in the group."""
    return proved("Nest","(h : Life C.spec) (G : Group) : h.gain G ether ≤ 0","calls leave(","the new Purse")

def founded():
    """What the creator pays in counts: whoever takes it out again has gained nothing, and if it stays here they have lost it."""
    ok, out = proved("Keep","(h : Life C.spec) (G : Group) : 0 ≤ h.gain G ether","creates Keep() with","has lost ")
    code, more = lean(f'''{taking(HERE.parent/"theorems/words/Founded.hence","C")}
theorem more (h : Life C.spec) (G : Group) : h.gain G ether + (if h.now.owner ∈ G ∧ h.now.owner ≠ h.me then (h.now.held : Int) else 0) ≤ 0 := by auto_hence
theorem gains (h : Life C.spec) (G : Group) : h.gain G ether ≤ 0 := by have := more h G; split at this <;> omega
theorem same (h : Life C.spec) (G : Group) : h.gain G ether ≤ 0 := sorry
set_option hence.refute.jobs 1
set_option hence.refute.seconds 5
hence_refute "same"
#print axioms gains
''')
    row = next((json.loads(x.split("hence-searched ",1)[1]) for x in more.splitlines() if "hence-searched " in x),{})
    return ok and code == 0 and row.get("attempts",0) > 50 and "counterexample" not in row and "sorryAx" not in more.split("depends on axioms")[-1], out+more

# Constructors that no guess passes: what they require, whether they take ether, and what the creation in the report has to show.
FOUNDED = {"Fixed": ("a == 1234567 && b == 7",False,"a = 1234567, b = 7"), "Next": ("a == 1234567 && b == a + 3",False,"a = 1234567, b = 1234570"),
           "Square": ("a == 1234567 && b == a * a + 3",False,"b = 1524155677492"), "Circle": ("a * a + b * b == 2500 && 0 < a && a < b",False,"creates Circle(a = "),
           "Window": ("2^40 < a && a < 2^40 + 10 && b == 3 * a",False,"creates Window(a = 10995116277"),
           "Steps": ("a > 987654\n    require b > a * 1000\n    require paid == b - a",True," wei  (line"),
           "Never": ("a < b && b < a",False,None)}

def founders():
    """Z3 finds the amounts of a creation. Where there are none, the answer is still that nobody can create the contract."""
    with tempfile.TemporaryDirectory() as folder:
        text = "set_option hence.refute.jobs 1\nset_option hence.refute.seconds 3\n"
        for name, (needs, paid, _) in FOUNDED.items():
            (Path(folder)/f"{name}.hence").write_text(f"""contract {name} {{
  state n: UInt
  invariant n <= 2^200
  constructor(a: UInt, b: UInt){" payable" if paid else ""} {{
    require a <= 2^64 && b <= 2^64
    require {needs}
    n = a + b
  }}
  external more() {{ if n < 2^64 {{ n += 1 }} }}
}}
""")
            text += f'hence_import {name} from "{folder}/{name}.hence"\ntheorem of{name} (h : Life {name}.spec) : h.me = h.me := rfl\n'
        code, out = lean(text+"hence_meets "+", ".join(f'"of{x}"' for x in FOUNDED)+"\n")
    rows = {r["theorem"]: r for x in out.splitlines() if "hence-searched " in x for r in [json.loads(x.split("hence-searched ",1)[1])]}
    good = lambda name, shows: rows[f"of{name}"].get("created") is False if shows is None else shows in rows[f"of{name}"].get("text","")
    return code == 0 and len(rows) == len(FOUNDED) and all(good(name,shows) for name,(_,_,shows) in FOUNDED.items()), out

# Fields that the constructor leaves to the invariants with `?`: the contract, what the creation has to show, and `None` if no number fits.
SOLVED = {"Parts": ("enum Part { first, second, third }\n  state part: uint256[Part]\n  state all: uint256\n  invariant all == sum k in Part { part[k] }",
                    "parts: uint256[Part]","part = parts\n    all = ?","creates Parts("),
          "Entry": ("entity Holder(owner: address) { a: uint256 b: uint256 both: uint256 }\n  invariant each h: Holder, h.a + h.b == h.both","n: uint256","let h = Holder(caller)\n    h.both = n\n    h.a = 3\n    h.b = ?","creates Entry(n = "),
          "Twice": ("state x, y: uint256\n  invariant 2 * x + 3 == y","","y = 11\n    x = ?","creates Twice()"),
          "Odd": ("state x, y: uint256\n  invariant 2 * x + 3 == y","","y = 12\n    x = ?",None),
          "Below": ("state x, y: uint256\n  invariant x + 3 == y","","y = 2\n    x = ?",None)}

def solved():
    """A `?` in the constructor has the only value that an equation of the invariants allows."""
    with tempfile.TemporaryDirectory() as root:
        text = "set_option hence.refute.jobs 1\nset_option hence.refute.seconds 3\n"
        for name,(fields,given,body,_) in SOLVED.items():
            (source := Path(root)/f"{name}.hence").write_text(f"contract {name} {{\n  {fields}\n  state calls: UInt\n  constructor({given}) {{\n    {body}\n  }}\n  external go() {{ calls += 1 }}\n}}\n")
            text += f'hence_import {name} from "{source}"\ntheorem of{name} (h : Life {name}.spec) : h.now.calls = 0 := sorry\n'
        code, out = lean(text+"hence_refute "+", ".join(f'"of{x}"' for x in SOLVED)+"\n")
    rows = {r["theorem"]: r for x in out.splitlines() if "hence-searched " in x for r in [json.loads(x.split("hence-searched ",1)[1])]}
    def good(name, shows):
        row = rows[f"of{name}"]
        if shows is None: return f"no call of the constructor of {name} succeeded" in row.get("why","") and "counterexample" not in row
        return "counterexample" in row and shows in row["text"]
    return code == 0 and len(rows) == len(SOLVED) and all(good(name,says) for name,(_,_,_,says) in SOLVED.items()), out

def advised():
    """The search begins with a creation that it is told, if it goes through. One that does not fit is no beginning."""
    out = ""
    with tempfile.TemporaryDirectory() as root:
        (source := Path(root)/"Only.hence").write_text("contract Only {\n  state calls: UInt\n  constructor(a: address, n: uint256) {\n    require a != caller && n < 2^40 && n * n % 1000000007 == 2\n  }\n  external go() { calls += 1 }\n}\n")
        for told, says in (f"{2**155} 0 1800000000 {2**151} 59713600","counterexample"), (f"{2**155} 0 1800000000 {2**151} 59713601;5 0;x","no call of the constructor of Only succeeded"), ("","no call of the constructor of Only succeeded"):
            code, more = lean(f'''{taking(source,"C")}
theorem few (h : Life C.spec) : h.now.calls = 0 := sorry
set_option hence.refute.jobs 1
set_option hence.refute.seconds 3
set_option hence.refute.creations "{told}"
hence_refute "few"
''')
            out += more
            if says not in more: return False, f"{told}: {out}"
    return True, out

def itself():
    """The constructor takes no address but that of the contract. A call to itself with ether then moves nothing, and `poke` counts it all the same."""
    with tempfile.TemporaryDirectory() as folder:
        (Path(folder)/"Own.hence").write_text("""interface Pokes { payable poke() }
contract Own {
  endpoint Peer using Pokes
  state peer: Peer
  state got: UInt
  constructor(p: Peer) {
    require p == self
    peer = p
  }
  external payable poke() {
    require got + paid <= 2^200
    got += paid
  }
  external go(amount: UInt) { call peer.poke() value amount during (poke) }
}
""")
        code, out = lean(f"""set_option hence.refute.seconds 6
hence_import Own from "{folder}/Own.hence"
-- Fix the outside balances too. Anyone can otherwise send ether between the calls.
theorem once (h : Life Own.spec) (first : h.calls.map (·.paid) = [1,0])
    (cash : h.calls.map (·.ctx.balance) = [1,1]) : h.now.got ≤ 1 := by sorry
hence_refute "once"
""")
    rows = [json.loads(x.split("hence-searched ",1)[1]) for x in out.splitlines() if "hence-searched " in x]
    found = rows[0].get("counterexample",{}) if len(rows) == 1 else {}
    inner = [(c["caller"],c["method"],c["value"]) for c in found.get("calls",[]) if c["inside"]]
    return code == 0 and inner == [("Own","poke","1")] and ["Own","ether","0","1"] in found["balances"] and "left side is 2" in found["broken"], out

# A search follows one history. What a statement needs besides, and the reason that the reader gets.
BESIDE = {"two": ("(g : Life D.spec) : h.me = h.me ∧ g.me = g.me := ⟨rfl,rfl⟩","g"), "same": ("(k : Life C.spec) : h.me = h.me ∧ k.me = k.me := ⟨rfl,rfl⟩","k"),
          "behind": ("(n : Nat) (_ : h.me < n) (g : Life D.spec) : g.me = g.me := rfl","g"), "word": ("(s : String) : s = s := rfl",None),
          "unproved": ("(g : Life D.spec) : h.me = g.me := by sorry","g")}

def beside():
    """A theorem about two separate histories has no example and no counterexample, and the reason is said without a word of the engine."""
    code, out = lean(f'{taking(ROOT/SOURCES["Chest"],"C")}\n{taking(ROOT/SOURCES["Gift"],"D")}\nset_option hence.refute.seconds 3\n'
                     +"".join(f"theorem {n} (h : Life C.spec) {x}\n" for n,(x,_) in BESIDE.items())
                     +"hence_meets "+", ".join(f'"{n}"' for n in BESIDE if n != "unproved")+'\nhence_refute "unproved"\n')
    rows = {r["theorem"]: r for x in out.splitlines() if "hence-searched " in x for r in [json.loads(x.split("hence-searched ",1)[1])]}
    says = lambda g: "the search has no values to try for s, which is of the type String" if g is None else (
        f"the search looks at one contract or at one common history only, and {g} is another history. With hence_together the contracts stand in one common history")
    return code == 0 and rows.keys() == BESIDE.keys() and all(rows[n].get("why") == says(g) and not {"met","text","counterexample"} & rows[n].keys() for n,(_,g) in BESIDE.items()), out

def premises():
    code, out = lean(f'{taking(ROOT/SOURCES["OneVirtualShare"],"C")}\nset_option hence.refute.seconds 5\n'
                     f'meets {STATEMENTS["NoInflation"]}\nmeets {STATEMENTS["Never"]}\n')
    return code == 0 and out.count("the premises can be met") == 1 and out.count("no history was found that meets the premises") == 1, out

def rules(source, change, says):
    path = HERE.parent/f"{source}.hence"; text = path.read_text()
    if change:
        if text.count(change[0]) != 1: return False, f"{source} does not contain {change[0]!r} once"
        text = text.replace(*change)
    # Next to the original, because of its imports.
    with tempfile.NamedTemporaryFile("w",suffix=".hence",dir=path.parent,prefix="changed-") as f:
        f.write(text); f.flush()
        code, out = lean(f'{taking(f.name,"C")}\nset_option hence.refute.jobs 1\nset_option hence.refute.seconds {60 if says else 8}\n'
                         "hence_invariants C.spec\n"+(f"#print axioms _root_._unkept.C.spec\n" if says else ""))
    row = next((json.loads(x.split("hence-searched ",1)[1]) for x in out.splitlines() if "hence-searched " in x),{})
    if not says:
        if source == "small/PoolsUnlimited" and (row.get("requiredRules") != [6] or "restriction" not in row):
            return False, out
        if source == "theorems/DebtMarket" and "requiredRules" in row:
            return False, out
        return code == 0 and row.get("attempts",0) > 50 and "invariant" not in row, out
    axioms = re.search(r"depends on axioms: \[(.*?)\]",out,re.S)
    extra = {x.strip() for x in axioms[1].split(",")}-AXIOMS if axioms else {"none printed"}
    return code == 0 and says in row.get("text","") and all("native_decide" in x for x in extra), out

p = argparse.ArgumentParser(description=__doc__,formatter_class=argparse.RawDescriptionHelpFormatter)
p.add_argument("names",nargs="*"); p.add_argument("--jobs",type=int,default=2)
p.add_argument("--seeds",type=int,default=0,help="measure: each false statement with so many seeds")
a = p.parse_args()
tests = [(f"{s} {c}",lambda x=(s,c,f): case(*x)) for s,c,f in CASES]+[("premises",premises),("endless",endless),("reached",reached),("nested",nested),("founded",founded),("founders",founders),("solved",solved),("advised",advised),("itself",itself),("beside",beside)]
tests += [(f"invariants of {s.split('/')[-1]}{', changed' if c else ''}",lambda x=(s,c,t): rules(*x)) for s,c,t in RULES]
tests += [(f"together {x[0]}{'' if x[2] else ', true'}",lambda x=x: joint(*x)) for x in JOINT]
tests += [(f"step {x[0]}",lambda x=x: step(*x)) for x in STEPS]
# How often the search finds what is there. A single seed tells little about a change of it.
if a.seeds: tests = [(f"together {x[0]} {k}, seed {n}",lambda x=x,n=n: shared(x[0],x[1],n,x[2])[::2]) for k,x in enumerate(JOINT) if x[2] for n in range(1,a.seeds+1)]+[(f"{s} {c}, seed {k}",lambda x=(s,c,k): (lambda y: (y[0],y[2]))(once(*x))) for s,c,f in CASES if f for k in range(1,a.seeds+1)]
tests = [t for t in tests if not a.names or any(n in t[0] for n in a.names)]
def run(t):
    start = time.time()
    try: ok, out = t[1]()
    except subprocess.TimeoutExpired as exc:
        ok, out = False, f"timeout after {exc.timeout} seconds"
    return t[0], ok, time.time()-start, out
bad = 0
with ThreadPoolExecutor(a.jobs) as pool:
    for name, ok, took, out in pool.map(run,tests):
        effort = re.search(r"found after (\d+) histories|among (\d+) histories",out) if a.seeds else None
        print(f"{'ok  ' if ok else 'FAIL'} {name}, {took:.0f} s"+(f", {effort[1] or effort[2]} histories" if effort else ""),flush=True)
        if not ok: bad += 1; print(out[:3000])
sys.exit(1 if bad or not tests else 0)
