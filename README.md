# New Van der Waerden Lower Bounds `w(2; 3, t)` for `t = 40, 41, 42` (Lean 4 Kernel-Checked Certificates)

**Author:** Rodrigue ROLAND ([ORCID 0009-0007-1319-7083](https://orcid.org/0009-0007-1319-7083))  
**Date:** December 20, 2026  

## Main Results

We establish three new Van der Waerden lower bounds for `w(2; 3, t)` (OEIS [A171081](https://oeis.org/A171081)), extending beyond `t = 39` (`w(2; 3, 39) > 1418`), each backed by a standalone **Lean 4.36.0** kernel-checked certificate (`decide +kernel`, zero `sorry`, zero `native_decide`, zero Mathlib dependencies):

| Parameter `t` | Proved Lower Bound | Witness Length `N` | Lean 4 Certificate |
| :---: | :---: | :---: | :--- |
| **`t = 40`** | **`w(2; 3, 40) >= 1457`** (`> 1456`) | `1456` | `VdW_3_40_gt_1456.lean` |
| **`t = 41`** | **`w(2; 3, 41) >= 1497`** (`> 1496`) | `1496` | `VdW_3_41_gt_1496.lean` |
| **`t = 42`** | **`w(2; 3, 42) >= 1534`** (`> 1533`) | `1533` | `VdW_3_42_gt_1533.lean` |

Each certificate proves that there exists a 2-coloring of `[1..N]` (`0` = red, `1` = blue) containing **no monochromatic 3-term arithmetic progression in red** and **no monochromatic `t`-term arithmetic progression in blue**.

## Quick Verification

```bash
# 1. Independent zero-dependency Python 3 verification + Lean bitmask cross-check
python3 verify_vdw_3_40_to_42.py

# 2. Formal Lean 4 kernel verification (Lean 4.36.0, ~1 s each)
lean VdW_3_40_gt_1456.lean
lean VdW_3_41_gt_1496.lean
lean VdW_3_42_gt_1533.lean
```

## Repository Contents

- `VdW_3_40_gt_1456.lean`, `VdW_3_41_gt_1496.lean`, `VdW_3_42_gt_1533.lean` — Standalone Lean 4 certificates (`decide +kernel`).
- `witness_w2_3_40_N1456.txt`, `witness_w2_3_41_N1496.txt`, `witness_w2_3_42_N1533.txt` — Raw binary 2-colorings (`0`/`1`).
- `verify_vdw_3_40_to_42.py` — Independent Python 3 verifier and bitmask consistency checker.
- `SHA256SUMS.txt` — SHA-256 integrity hashes for all files.
- `LICENSE` — MIT License.

## Citation

```bibtex
@misc{roland2026vdw3_40_42,
  author       = {Roland, Rodrigue},
  title        = {New Van der Waerden Lower Bounds w(2; 3, t) for t = 40, 41, 42 (Lean 4 Certificates)},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  note         = {ORCID: 0009-0007-1319-7083}
}
```
