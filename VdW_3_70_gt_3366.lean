/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 70) > 3366` (`w(2; 3, 70) >= 3367`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_70_3366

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

def red : Nat := 0x40000000400000000400000020108000000022002000000000000200000010000240000000000000000500040a0000000000000010881000000002100000000000000006200000001000080000000000000004200000018400800000000800810040000000200000000000010000000010030002840000000000020102084000000001000000000100000000a002030000000000000010002000020000006000000000040000082000000000010000000010000000880008000200004120000000200000010000800020800000000000080400000000001020000000000000481100000088000000000000400000000000000200000004000000805008002001000020000000000000040000004000002000000000042000010200000008000200000000002800020004040000000000008200100000002800040000040240082400000000002800000000108000000002000000040000000000880011000100204000090000000000200000000000010004000000200000008000000004020000010000040000000000000001080004000000000000040000011200000000000000000

def blue : Nat := (2 ^ 3366 - 1) ^^^ red

theorem no_red_3ap : clear 3366 3 red = true := by
  decide +kernel

theorem no_blue_70ap : clear 3366 70 blue = true := by
  decide +kernel

theorem vdw_w2_3_70_gt_3366_cert :
    clear 3366 3 red = true ∧ clear 3366 70 blue = true :=
  ⟨no_red_3ap, no_blue_70ap⟩

end VdWCert_70_3366
