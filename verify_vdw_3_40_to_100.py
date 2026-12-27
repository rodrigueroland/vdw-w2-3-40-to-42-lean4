#!/usr/bin/env python3
"""
Independent zero-dependency verifier for all 61 Van der Waerden lower-bound certificates
w(2; 3, t) for t = 40..100 (up to w(2; 3, 100) >= 6001).

Verifies:
  1. Zero monochromatic 3-AP in color 0 (red) and zero monochromatic t-AP in color 1 (blue).
  2. Exact bit-for-bit equality between each witness .txt file and the hex `red` mask in its .lean file.

Author: Rodrigue ROLAND (ORCID 0009-0007-1319-7083)
Date:   2026-12-27
"""

from __future__ import annotations
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
CASES = [
    (40, 1458, "witness_w2_3_40_N1458.txt", "VdW_3_40_gt_1458.lean"),
    (41, 1496, "witness_w2_3_41_N1496.txt", "VdW_3_41_gt_1496.lean"),
    (42, 1533, "witness_w2_3_42_N1533.txt", "VdW_3_42_gt_1533.lean"),
    (43, 1573, "witness_w2_3_43_N1573.txt", "VdW_3_43_gt_1573.lean"),
    (44, 1613, "witness_w2_3_44_N1613.txt", "VdW_3_44_gt_1613.lean"),
    (45, 1654, "witness_w2_3_45_N1654.txt", "VdW_3_45_gt_1654.lean"),
    (46, 1686, "witness_w2_3_46_N1686.txt", "VdW_3_46_gt_1686.lean"),
    (47, 1728, "witness_w2_3_47_N1728.txt", "VdW_3_47_gt_1728.lean"),
    (48, 1766, "witness_w2_3_48_N1766.txt", "VdW_3_48_gt_1766.lean"),
    (49, 1810, "witness_w2_3_49_N1810.txt", "VdW_3_49_gt_1810.lean"),
    (50, 1912, "witness_w2_3_50_N1912.txt", "VdW_3_50_gt_1912.lean"),
    (51, 1986, "witness_w2_3_51_N1986.txt", "VdW_3_51_gt_1986.lean"),
    (52, 2018, "witness_w2_3_52_N2018.txt", "VdW_3_52_gt_2018.lean"),
    (53, 2131, "witness_w2_3_53_N2131.txt", "VdW_3_53_gt_2131.lean"),
    (54, 2175, "witness_w2_3_54_N2175.txt", "VdW_3_54_gt_2175.lean"),
    (55, 2254, "witness_w2_3_55_N2254.txt", "VdW_3_55_gt_2254.lean"),
    (56, 2305, "witness_w2_3_56_N2305.txt", "VdW_3_56_gt_2305.lean"),
    (57, 2387, "witness_w2_3_57_N2387.txt", "VdW_3_57_gt_2387.lean"),
    (58, 2458, "witness_w2_3_58_N2458.txt", "VdW_3_58_gt_2458.lean"),
    (59, 2571, "witness_w2_3_59_N2571.txt", "VdW_3_59_gt_2571.lean"),
    (60, 2602, "witness_w2_3_60_N2602.txt", "VdW_3_60_gt_2602.lean"),
    (61, 2656, "witness_w2_3_61_N2656.txt", "VdW_3_61_gt_2656.lean"),
    (62, 2754, "witness_w2_3_62_N2754.txt", "VdW_3_62_gt_2754.lean"),
    (63, 2854, "witness_w2_3_63_N2854.txt", "VdW_3_63_gt_2854.lean"),
    (64, 2869, "witness_w2_3_64_N2869.txt", "VdW_3_64_gt_2869.lean"),
    (65, 2909, "witness_w2_3_65_N2909.txt", "VdW_3_65_gt_2909.lean"),
    (66, 3086, "witness_w2_3_66_N3086.txt", "VdW_3_66_gt_3086.lean"),
    (67, 3187, "witness_w2_3_67_N3187.txt", "VdW_3_67_gt_3187.lean"),
    (68, 3235, "witness_w2_3_68_N3235.txt", "VdW_3_68_gt_3235.lean"),
    (69, 3315, "witness_w2_3_69_N3315.txt", "VdW_3_69_gt_3315.lean"),
    (70, 3366, "witness_w2_3_70_N3366.txt", "VdW_3_70_gt_3366.lean"),
    (71, 3414, "witness_w2_3_71_N3414.txt", "VdW_3_71_gt_3414.lean"),
    (72, 3595, "witness_w2_3_72_N3595.txt", "VdW_3_72_gt_3595.lean"),
    (73, 3622, "witness_w2_3_73_N3622.txt", "VdW_3_73_gt_3622.lean"),
    (74, 3723, "witness_w2_3_74_N3723.txt", "VdW_3_74_gt_3723.lean"),
    (75, 3775, "witness_w2_3_75_N3775.txt", "VdW_3_75_gt_3775.lean"),
    (76, 3871, "witness_w2_3_76_N3871.txt", "VdW_3_76_gt_3871.lean"),
    (77, 3997, "witness_w2_3_77_N3997.txt", "VdW_3_77_gt_3997.lean"),
    (78, 4097, "witness_w2_3_78_N4097.txt", "VdW_3_78_gt_4097.lean"),
    (79, 4165, "witness_w2_3_79_N4165.txt", "VdW_3_79_gt_4165.lean"),
    (80, 4217, "witness_w2_3_80_N4217.txt", "VdW_3_80_gt_4217.lean"),
    (81, 4274, "witness_w2_3_81_N4274.txt", "VdW_3_81_gt_4274.lean"),
    (82, 4309, "witness_w2_3_82_N4309.txt", "VdW_3_82_gt_4309.lean"),
    (83, 4557, "witness_w2_3_83_N4557.txt", "VdW_3_83_gt_4557.lean"),
    (84, 4639, "witness_w2_3_84_N4639.txt", "VdW_3_84_gt_4639.lean"),
    (85, 4705, "witness_w2_3_85_N4705.txt", "VdW_3_85_gt_4705.lean"),
    (86, 4785, "witness_w2_3_86_N4785.txt", "VdW_3_86_gt_4785.lean"),
    (87, 4856, "witness_w2_3_87_N4856.txt", "VdW_3_87_gt_4856.lean"),
    (88, 4901, "witness_w2_3_88_N4901.txt", "VdW_3_88_gt_4901.lean"),
    (89, 4971, "witness_w2_3_89_N4971.txt", "VdW_3_89_gt_4971.lean"),
    (90, 5157, "witness_w2_3_90_N5157.txt", "VdW_3_90_gt_5157.lean"),
    (91, 5283, "witness_w2_3_91_N5283.txt", "VdW_3_91_gt_5283.lean"),
    (92, 5359, "witness_w2_3_92_N5359.txt", "VdW_3_92_gt_5359.lean"),
    (93, 5426, "witness_w2_3_93_N5426.txt", "VdW_3_93_gt_5426.lean"),
    (94, 5562, "witness_w2_3_94_N5562.txt", "VdW_3_94_gt_5562.lean"),
    (95, 5684, "witness_w2_3_95_N5684.txt", "VdW_3_95_gt_5684.lean"),
    (96, 5817, "witness_w2_3_96_N5817.txt", "VdW_3_96_gt_5817.lean"),
    (97, 5857, "witness_w2_3_97_N5857.txt", "VdW_3_97_gt_5857.lean"),
    (98, 5877, "witness_w2_3_98_N5877.txt", "VdW_3_98_gt_5877.lean"),
    (99, 5939, "witness_w2_3_99_N5939.txt", "VdW_3_99_gt_5939.lean"),
    (100, 6000, "witness_w2_3_100_N6000.txt", "VdW_3_100_gt_6000.lean"),
]


def has_mono_ap(bits: str, target_ch: str, k: int) -> tuple[bool, tuple[int, int] | None]:
    n = len(bits)
    max_d = (n - 1) // (k - 1)
    for d in range(1, max_d + 1):
        limit = n - (k - 1) * d
        for a in range(limit):
            if bits[a] != target_ch:
                continue
            ok = True
            for j in range(1, k):
                if bits[a + j * d] != target_ch:
                    ok = False
                    break
            if ok:
                return True, (a + 1, d)
    return False, None


def main() -> int:
    for t, n, txt_name, lean_name in CASES:
        bits = (HERE / txt_name).read_text(encoding="ascii").strip()
        assert len(bits) == n, f"{txt_name}: expected len {n}, got {len(bits)}"
        assert set(bits) <= {"0", "1"}, f"{txt_name}: invalid characters"

        hit3, info3 = has_mono_ap(bits, "0", 3)
        assert not hit3, f"t={t}: found red 3-AP at {info3}"

        hitt, infot = has_mono_ap(bits, "1", t)
        assert not hitt, f"t={t}: found blue {t}-AP at {infot}"

        red_int = 0
        for idx, ch in enumerate(bits):
            if ch == "0":
                red_int |= 1 << idx
        lean_txt = (HERE / lean_name).read_text(encoding="utf-8")
        m = re.search(r"def\s+red\s*:\s*Nat\s*:=\s*(0x[0-9a-fA-F]+)", lean_txt)
        assert m is not None, f"{lean_name}: missing red hex mask"
        assert int(m.group(1), 16) == red_int, f"{lean_name}: red mask mismatch vs {txt_name}"

        n0 = bits.count("0")
        n1 = bits.count("1")
        print(f"[PASS] w(2; 3, {t:3d}) > {n:4d} (>= {n + 1:4d}) | red(0)={n0:3d}, blue(1)={n1:4d} | Lean mask exact")

    print(f"ALL {len(CASES)} VAN DER WAERDEN LOWER-BOUND CERTIFICATES (t=40..100) VERIFIED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
