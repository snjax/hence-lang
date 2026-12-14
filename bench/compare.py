"""Compare each measured call against the cheapest compiler configuration."""


def compare(rows, require_group_win=False, require_call_win=False):
    candidate, *others = rows
    # A compiler that reproduced the candidate bytes contributes an exact tie.
    if len(candidate["settings"]) > 1:
        others.append(candidate)
    assert others, "no comparator"
    failures = []
    if (require_group_win or require_call_win) and candidate["deploy"] >= min(r["deploy"] for r in others):
        failures.append("deploy")
    for row in rows:
        assert candidate["totals"].keys() == row["totals"].keys()
        for group, total in row["totals"].items():
            cases = row.get("calls", row)[group]
            assert cases.keys() == candidate.get("calls", candidate)[group].keys()
            assert cases and sum(cases.values()) == total
    for group, total in candidate["totals"].items():
        cases = candidate.get("calls", candidate)[group]
        gaps = {key: gas - min(r.get("calls", r)[group][key] for r in others) for key, gas in cases.items()}
        wins = sum(gap < 0 for gap in gaps.values())
        worst = max(gaps, key=gaps.get)
        print(f"{group}: cheaper in {wins}/{len(cases)}, largest gas delta vs best "
              f"{worst} {gaps[worst]:+d}")
        if require_group_win and total >= min(r["totals"][group] for r in others):
            failures.append(group)
        if require_call_win and group not in ("failures", "revert"):
            failures.extend(f"{group}.{key}" for key, gap in gaps.items() if gap >= 0)
    if failures:
        raise ValueError(f"candidate is not cheaper in {failures}")
