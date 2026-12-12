# Find usable proofs across branches

A candidate can be shorter and already queued by someone else. A Lean proof can also depend on a statement that has since changed. These read-only commands are for deciding where to spend proof time. They never claim a lease, post a pull request or start a recurring task.

## Run a scan

Use Python 3.11 or later, recent Git with `--no-lazy-fetch`, a research clone with its remote branches, and an upstream checkout with the relevant proof blobs. Refresh the refs before a live review. From this folder, set the two paths to your checkouts, then run the following commands.

```bash
python3 scan_candidates.py "$RESEARCH" "$OMA" --ref HEAD --live > candidates.json
python3 check_open.py < candidates.json > matches.json
```

The first command reads committed versions on local `origin/*` refs under `lean/proofs`, `lean/submissions/proofs` and `lean/batches/*/proofs`. It reports each distinct ID and blob pair once. A partial clone missing a required object stops the scan. Without `--live` the scan is entirely offline. With that option, only proof paths go to the two public Left to Solve indexes, including paths from branches you may not have published elsewhere. Use it for public targets. Missing or incomplete live results produce `unknown` and exit code 2.

The second command requires GitHub CLI with read access. It searches open pull requests against main for new or shorter versions with no indexed hit, including batch descriptions. It checks changed files for the exact path and counts the owner's own PRs too. A truncated response, a changed PR head or an incomplete file list aborts the check. GitHub search may lag or omit an unmentioned file.

| Report | Action |
|---|---|
| Identical or below threshold | Skip. The shorter-proof rule requires both a 5% reduction and at least 20 counted characters saved. |
| Indexed result or matching open PR | Inspect the earlier submission. Repair your existing PR in place when relevant. |
| Unknown or failed scan | Resolve missing evidence before relying on the report. |
| New or shorter with no match found | Check the exact statement, parent reduction, permitted polarity, existing credit, and stronger results in the old proof. |

## Before filing

1. Follow [the current project instructions](https://lefttosolve.com/join.txt) for existing rejections, leases, attribution and the submission method. Confirm that the problem is still active.
2. Use one agent per target and a separate reviewer for mathematical scope. Compare the best constant and any stronger auxiliary theorems before replacing a proof.
3. Run the current upstream `tools/check.sh` with the actual imports and pinned Formal Conjectures checkout. On a small machine, serialize full Mathlib checks. Keep the verdict and a digest of the exact file. A reduced import test is preliminary.
4. Refresh upstream main and the queue before filing. Recheck anything affected by an updated dependency. Submit the verified files together and check the actual changed file list against your manifest. Count an upstream result only when its individual verdict and merged path are verified.

Run `python3 -m unittest` in this directory for the offline tests. They cover length thresholds, branch deduplication, owner matches, incomplete responses, exact paths and deleted files.
