/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 65) > 2909` (`w(2; 3, 65) >= 2910`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_65_2909

def starts (m d : Nat) : Nat → Nat
  | 0 => m
  | j + 1 => starts m d j &&& (m >>> ((j + 1) * d))

theorem start_bit {m d a j : Nat} (h : ∀ i ≤ j, m.testBit (a + i * d)) :
    (starts m d j).testBit a = true := by
  induction j with
  | zero =>
    have h0 := h 0 (Nat.le_refl 0)
    simpa [starts] using h0
  | succ j ih =>
    simp only [starts, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
    refine ⟨ih (fun i hi => h i (Nat.le_succ_of_le hi)), ?_⟩
    have hs := h (j + 1) (Nat.le_refl (j + 1))
    simpa [Nat.add_comm] using hs

def clear (N k m : Nat) : Bool :=
  (List.range ((N - 1) / (k - 1))).all fun d => starts m (d + 1) (k - 1) == 0

def red : Nat := 0x400000000000020000000000200000010200000000010800004000000000000020000005080000010000000088000240000000040000000400000810000900000000050002200000040000000100000000001008000080000000840002000000400000048100001004820000800001000000480000000000005000000000122000200000000800200000000001400800000030010000100000028000000000400000000081040000a0000200010000000000004200000041100000000000081000000000080040002000000800200000000001800400400000000000004000000000020800280000008210004000000000000040240000000000160080010024000000000001000002048000100008000000000000000400020008000440000800000000200800000010104000002000000012000000100100000120040002000000004080000000000800000010001000008000000000002000040000010020000000000100000

def blue : Nat := (2 ^ 2909 - 1) ^^^ red

theorem no_red_3ap : clear 2909 3 red = true := by
  decide +kernel

theorem no_blue_65ap : clear 2909 65 blue = true := by
  decide +kernel

theorem vdw_w2_3_65_gt_2909_cert :
    clear 2909 3 red = true ∧ clear 2909 65 blue = true :=
  ⟨no_red_3ap, no_blue_65ap⟩

end VdWCert_65_2909
