/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 64) > 2869` (`w(2; 3, 64) >= 2870`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_64_2869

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

def red : Nat := 0x2000000000010200000000004000020002000800040000000000409000000010000800200100200200000012000000010000008202000000240100000000040000880004001000080000000000040004000200004810000020000000000009002000401a00000000000900800000000000008002104000000500041000000000008000000000000080080060000000000100040000010000800400000000020400000000000220800000100000000000002000100001400008204000000000800000000050000002000020030000000400a0000000000100040000000100011200000000028000000000000480000020000040001048020000204800000080000010000840000000400004020000000000200000000800000110002800000000240002040000080000000800000000900004400000006000000408000001000000000000008000042000000000102000000100000000001000000000000080

def blue : Nat := (2 ^ 2869 - 1) ^^^ red

theorem no_red_3ap : clear 2869 3 red = true := by
  decide +kernel

theorem no_blue_64ap : clear 2869 64 blue = true := by
  decide +kernel

theorem vdw_w2_3_64_gt_2869_cert :
    clear 2869 3 red = true ∧ clear 2869 64 blue = true :=
  ⟨no_red_3ap, no_blue_64ap⟩

end VdWCert_64_2869
