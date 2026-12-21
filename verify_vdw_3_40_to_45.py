#!/usr/bin/env python3
"""
Independent zero-dependency verifier for the six Van der Waerden lower-bound certificates:
  - w(2; 3, 40) > 1456  (w(2; 3, 40) >= 1457)
  - w(2; 3, 41) > 1496  (w(2; 3, 41) >= 1497)
  - w(2; 3, 42) > 1533  (w(2; 3, 42) >= 1534)
  - w(2; 3, 43) > 1566  (w(2; 3, 43) >= 1567)
  - w(2; 3, 44) > 1613  (w(2; 3, 44) >= 1614)
  - w(2; 3, 45) > 1649  (w(2; 3, 45) >= 1650)

Verifies:
  1. Zero monochromatic 3-AP in color 0 (red) and zero monochromatic t-AP in color 1 (blue).
  2. Exact bit-for-bit equality between each witness .txt file and the hex `red` mask in its .lean file.

Author: Rodrigue ROLAND (ORCID 0009-0007-1319-7083)
Date:   2026-12-21
"""

from __future__ import annotations
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
CASES = [
    (40, 1456, "witness_w2_3_40_N1456.txt", "VdW_3_40_gt_1456.lean"),
    (41, 1496, "witness_w2_3_41_N1496.txt", "VdW_3_41_gt_1496.lean"),
    (42, 1533, "witness_w2_3_42_N1533.txt", "VdW_3_42_gt_1533.lean"),
    (43, 1566, "witness_w2_3_43_N1566.txt", "VdW_3_43_gt_1566.lean"),
    (44, 1613, "witness_w2_3_44_N1613.txt", "VdW_3_44_gt_1613.lean"),
    (45, 1649, "witness_w2_3_45_N1649.txt", "VdW_3_45_gt_1649.lean"),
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
        print(f"[PASS] w(2; 3, {t}) > {n} (>= {n + 1}) | len={n}, red(0)={n0}, blue(1)={n1} | 0 red 3-AP, 0 blue {t}-AP | Lean mask exact match")

    print("ALL 6 VAN DER WAERDEN LOWER-BOUND CERTIFICATES (t=40..45) VERIFIED!")
    return 0


if __name__ == "__main__":
    sys.exit(main())
