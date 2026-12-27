/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 73) > 3622` (`w(2; 3, 73) >= 3623`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_73_3622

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

def red : Nat := 0x10000040000000000001000040000008080000000000900000000000000000200000000014004000000002000000000000000c0000004010000000880008100000000000000821100000000000600000040000000004000000022000002000000000000008410000030000000000001001020080000000400010000000020000000020060005080200000000040204108000080000000000000200000001000406000000000000002000400000000000c00000000008000010c00000000002000000002000000110001000040000824000000040000002000100000100000000000010080000000000204000000000000090220000011000000000000080000000000000040000000800000100a010004002000040000000000000080000008002004000000000084000020400000010000400000000004000040208080000000000010400200000805000000000080480100000000000405000000000200000000004000000000000200001100020000200408000120000008000400082000000020000000000000004018004000000040000020000080000000000000000100008000080400000000000022000000200000a000000400000800000000000000010000000

def blue : Nat := (2 ^ 3622 - 1) ^^^ red

theorem no_red_3ap : clear 3622 3 red = true := by
  decide +kernel

theorem no_blue_73ap : clear 3622 73 blue = true := by
  decide +kernel

theorem vdw_w2_3_73_gt_3622_cert :
    clear 3622 3 red = true ∧ clear 3622 73 blue = true :=
  ⟨no_red_3ap, no_blue_73ap⟩

end VdWCert_73_3622
