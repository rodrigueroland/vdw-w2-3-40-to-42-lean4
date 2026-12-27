/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 71) > 3414` (`w(2; 3, 71) >= 3415`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_71_3414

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

def red : Nat := 0x9100000040000000000000400021000000000000000040000100000080400000000200000008000000400100000000000008000000000120000408010001100022000000000040000000800000000210000000002800000000004820048040000040002800000010008200000000000040400080002800000000008000200000008100000840000000000800000400000040000000000000080001000800201402000000400000008000000000000004000000000000220000011024000000000000081000000000004020000000000002080002000100000008000000090400008000200022000000100000000100000000000820000040000000000c00000080000800100000000000000180800a000000010000000001000000000420810080000000000042800180100000000100000000000008000000040102002000000002004300000008400000000000000020001000000008c000000000000000108000000010221000000000000000a0400140000000000000000480001000000080000000000008008800000002100800000040000000040000000400002000000000

def blue : Nat := (2 ^ 3414 - 1) ^^^ red

theorem no_red_3ap : clear 3414 3 red = true := by
  decide +kernel

theorem no_blue_71ap : clear 3414 71 blue = true := by
  decide +kernel

theorem vdw_w2_3_71_gt_3414_cert :
    clear 3414 3 red = true ∧ clear 3414 71 blue = true :=
  ⟨no_red_3ap, no_blue_71ap⟩

end VdWCert_71_3414
