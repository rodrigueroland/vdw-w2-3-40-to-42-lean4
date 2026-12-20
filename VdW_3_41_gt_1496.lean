/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 41) > 1496` (`w(2; 3, 41) >= 1497`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_41_1496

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

def red : Nat := 0x800000001002000000000300000400000000284006100001800080020000000010000040000084820000000208008120004000090000000020011000400601000000000800400000000080844000000002100000000040000000a0000048000001400000000810100c001000022002020012001004000800008010000008080000004001200001020100080080040000900200000000400000100018002001000000050a2000000800000042000000000a402000000040

def blue : Nat := (2 ^ 1496 - 1) ^^^ red

theorem no_red_3ap : clear 1496 3 red = true := by
  decide +kernel

theorem no_blue_41ap : clear 1496 41 blue = true := by
  decide +kernel

theorem vdw_w2_3_41_gt_1496_cert :
    clear 1496 3 red = true ∧ clear 1496 41 blue = true :=
  ⟨no_red_3ap, no_blue_41ap⟩

end VdWCert_41_1496
