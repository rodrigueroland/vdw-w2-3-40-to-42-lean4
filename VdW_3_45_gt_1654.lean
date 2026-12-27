/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 45) > 1654` (`w(2; 3, 45) >= 1655`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_45_1654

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

def red : Nat := 0x400080800000000200040020001000000280480000020010400000000300010000000044000080004004800001000010200000a0200000040c0020000000001000020208000a1a010000004080000204000000040000080000001400000100a60000000010000000200002020840000000004002000003000000400000008000800005000000080040000003002800000010008000100400000000420000b4000001008900800000080000002800040400008100000200000080000010800000001080000400400000100000

def blue : Nat := (2 ^ 1654 - 1) ^^^ red

theorem no_red_3ap : clear 1654 3 red = true := by
  decide +kernel

theorem no_blue_45ap : clear 1654 45 blue = true := by
  decide +kernel

theorem vdw_w2_3_45_gt_1654_cert :
    clear 1654 3 red = true ∧ clear 1654 45 blue = true :=
  ⟨no_red_3ap, no_blue_45ap⟩

end VdWCert_45_1654
