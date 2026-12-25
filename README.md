# Lexicographic Enumeration of Projected Star Joins with Worst-Case Delay Linear in Tuple Width

## Supplementary material

This repository contains selected computational checks and Lean lemmas. The scripts use generated examples and require no external datasets.

Python checks compare pages and witness counts with direct enumeration,
exercise reduced circuits and transposes, and check arithmetic for exponent
49. Lean checks cover selected budget, cyclic scan, slice, basis and prefix
lemmas. These tests do not measure worst-case delay.

Install NumPy in the interpreter environment for area49. The typeset script
is named `check.py` here despite the old filename in its opening comment.
For the optional pressure check with the exponent 49, run
`python3 -B Checks/V3/r3/evidence/check.py --pressure`. This sets
`p = (49*w + 1) // 2` and imports two functions from
`Checks/V3/externalcheck/online_pressure.py`. Running the helper directly
uses a different, earlier parameter choice (`p = 640*w`). Its section and
page-size comments refer to that earlier version. The optional pressure
check is outside the recorded run.

## Replay

Clone or download a working copy. From the repository root use Python 3.11+
with assertions enabled. Run the commands independently.

* `python3 -B Checks/replay.py` runs 5 scripts in isolated Python
  processes, which ignore user-site packages. Some examples deliberately
  test incorrect variants as negative controls.
* `python3 -B Lean/replay.py` checks 5 files with 35 explicit axiom
  queries. Set LEAN_EXEC to the absolute path of the Lean 4.34.0 executable
  and MATHLIB_DIR to a built mathlib4 checkout at revision
  `5ed2965256430c3649e86755f9576b54eca72435`, with Lake dependencies
  built. The script downloads nothing.

The .out files and JSON records are prior results. Each replay overwrites
its logs and regenerates Checks/run.json or Lean/checks.json. Keep a clean
copy for comparison. Scripts check assertions or axiom reports and do not
compare hashes with the stored records. The Python cases are finite tests.
Each Lean file establishes only its literal statements. The collection
does not formally verify the full algorithm or asymptotic theorems.
