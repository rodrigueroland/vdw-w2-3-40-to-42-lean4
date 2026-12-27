/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 59) > 2571` (`w(2; 3, 59) >= 2572`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_59_2571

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

def red : Nat := 0x10000000000000081800000200000000000005800800040000800088000010200010000000000a00004000008a200000860000004000001000010000002100000040000080000000020000200904000100000000000090000000000000a000000000244000000000001000488000000002801000000060020000000000050000000000800000000102080001400000000200001000000084000000822000000000001020000000001000800040000810004000000000034008008000000400000080000002000410005000000104200080000000000000900800000000002c010002004800000000000200400409000020001000100000000002080004001000088000000400000040000000002020800000420000040400100020200000000008040000000000810000000000100000002000200000000000000

def blue : Nat := (2 ^ 2571 - 1) ^^^ red

theorem no_red_3ap : clear 2571 3 red = true := by
  decide +kernel

theorem no_blue_59ap : clear 2571 59 blue = true := by
  decide +kernel

theorem vdw_w2_3_59_gt_2571_cert :
    clear 2571 3 red = true ∧ clear 2571 59 blue = true :=
  ⟨no_red_3ap, no_blue_59ap⟩

end VdWCert_59_2571
