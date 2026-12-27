/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 46) > 1686` (`w(2; 3, 46) >= 1687`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_46_1686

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

def red : Nat := 0x200000000080000060200000000400c000010000000002000101000001080014801000020840000000001012000000a000004801000000008400000820000000500102001000000001004280800400040000040000000200400100090000000048200000001000000020000050010400000000a2000000400090a000000084000000080000020260000001090000200000100000008000000210100024002020000800840000000400008001400000100200000000480001000000800600800000600000000002020000010000020000000

def blue : Nat := (2 ^ 1686 - 1) ^^^ red

theorem no_red_3ap : clear 1686 3 red = true := by
  decide +kernel

theorem no_blue_46ap : clear 1686 46 blue = true := by
  decide +kernel

theorem vdw_w2_3_46_gt_1686_cert :
    clear 1686 3 red = true ∧ clear 1686 46 blue = true :=
  ⟨no_red_3ap, no_blue_46ap⟩

end VdWCert_46_1686
