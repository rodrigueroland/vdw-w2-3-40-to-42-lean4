/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 51) > 1986` (`w(2; 3, 51) >= 1987`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_51_1986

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

def red : Nat := 0x41000000002002100000008000020000110200000000000040000000000080002800000010040c0800000022100101400040000a000200000100800000000080004000000400001000600000002000002000500100400200820000000040000000010003088000000025000000000004400000001008000020100000010000000000800000040002440002000000001010000000084000000008280000000400000000000a000003018004400000a0020000040000101000008000080004000020000000040400010020000000000200001002020800804080c40204000000800000000000100008002000084000000000000

def blue : Nat := (2 ^ 1986 - 1) ^^^ red

theorem no_red_3ap : clear 1986 3 red = true := by
  decide +kernel

theorem no_blue_51ap : clear 1986 51 blue = true := by
  decide +kernel

theorem vdw_w2_3_51_gt_1986_cert :
    clear 1986 3 red = true ∧ clear 1986 51 blue = true :=
  ⟨no_red_3ap, no_blue_51ap⟩

end VdWCert_51_1986
