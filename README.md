# New Van der Waerden Lower Bounds `w(2; 3, t)` for `t = 40..45` (Lean 4 Kernel-Checked Certificates)

**Author:** Rodrigue ROLAND ([ORCID 0009-0007-1319-7083](https://orcid.org/0009-0007-1319-7083))  
**Date:** December 21, 2026 (v2.0.0; v1.0.0 covered `t = 40..42`)  
**Zenodo Concept DOI:** [10.5281/zenodo.25447538](https://doi.org/10.5281/zenodo.25447538)  

## Main Results

We establish six new Van der Waerden lower bounds for `w(2; 3, t)` (OEIS [A171081](https://oeis.org/A171081)), extending beyond `t = 39` (`w(2; 3, 39) > 1418`), each backed by a standalone **Lean 4.36.0** kernel-checked certificate (`decide +kernel`, zero `sorry`, zero `native_decide`, zero Mathlib dependencies):

| Parameter `t` | Proved Lower Bound | Witness Length `N` | Lean 4 Certificate | Release |
| :---: | :---: | :---: | :--- | :---: |
| **`t = 40`** | **`w(2; 3, 40) >= 1457`** (`> 1456`) | `1456` | `VdW_3_40_gt_1456.lean` | v1.0.0 |
| **`t = 41`** | **`w(2; 3, 41) >= 1497`** (`> 1496`) | `1496` | `VdW_3_41_gt_1496.lean` | v1.0.0 |
| **`t = 42`** | **`w(2; 3, 42) >= 1534`** (`> 1533`) | `1533` | `VdW_3_42_gt_1533.lean` | v1.0.0 |
| **`t = 43`** | **`w(2; 3, 43) >= 1567`** (`> 1566`) | `1566` | `VdW_3_43_gt_1566.lean` | **v2.0.0** |
| **`t = 44`** | **`w(2; 3, 44) >= 1614`** (`> 1613`) | `1613` | `VdW_3_44_gt_1613.lean` | **v2.0.0** |
| **`t = 45`** | **`w(2; 3, 45) >= 1650`** (`> 1649`) | `1649` | `VdW_3_45_gt_1649.lean` | **v2.0.0** |

Each certificate proves that there exists a 2-coloring of `[1..N]` (`0` = red, `1` = blue) containing **no monochromatic 3-term arithmetic progression in red** and **no monochromatic `t`-term arithmetic progression in blue**.

## Quick Verification

```bash
# 1. Independent zero-dependency Python 3 verification + Lean bitmask cross-check
python3 verify_vdw_3_40_to_45.py

# 2. Formal Lean 4 kernel verification (Lean 4.36.0, ~1 s each)
lean VdW_3_40_gt_1456.lean
lean VdW_3_41_gt_1496.lean
lean VdW_3_42_gt_1533.lean
lean VdW_3_43_gt_1566.lean
lean VdW_3_44_gt_1613.lean
lean VdW_3_45_gt_1649.lean
```

## Citation

```bibtex
@misc{roland2026vdw3_40_45,
  author       = {Roland, Rodrigue},
  title        = {New Van der Waerden Lower Bounds w(2; 3, t) for t = 40..45 (Lean 4 Certificates)},
  year         = {2026},
  month        = dec,
  publisher    = {Zenodo},
  doi          = {10.5281/zenodo.25447538},
  note         = {ORCID: 0009-0007-1319-7083}
}
```
