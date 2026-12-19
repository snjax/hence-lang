"use strict";

const extra = document.getElementById("amount");
const token = 10n ** 18n;
const balance = 1000n * token;
const rate = 10375n;
const scale = 10000n;
const normalize = raw => raw * rate / scale;

function update() {
  const payout = token + BigInt(extra.value);
  const quote = normalize(payout);
  const debit = normalize(balance) - normalize(balance - payout);
  const cover = (payout * rate + scale - 1n) / scale;
  const base = normalize(token);
  const fraction = (payout * rate % scale).toString().padStart(4, "0").replace(/0+$/, "");
  document.getElementById("amount-value").value = extra.value;
  document.getElementById("extra").textContent = extra.value;
  document.getElementById("fraction").textContent = (quote - base) + (fraction ? "." + fraction : "");
  document.getElementById("floor").textContent = quote - base;
  document.getElementById("debit").textContent = debit - base;
  document.getElementById("owed").textContent = cover - base;
  document.getElementById("gap").textContent = debit > quote ? "1 unit short" : "Exact match";
  document.querySelector('[data-round="down"]').classList.toggle("loss", debit > quote);
}
extra.addEventListener("input", update);
update();
document.querySelector(".slider").hidden = false;
