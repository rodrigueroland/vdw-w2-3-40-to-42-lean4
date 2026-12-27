/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 61) > 2656` (`w(2; 3, 61) >= 2657`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_61_2656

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

def red : Nat := 0x8000100000000000010000000000020000000000204000000000080400400000040100120008080000000800004001000000220080000008000000040002000800041000000000000012000100000008000010000000000004801000200d000000000004024000000000000040010020000002800208000000000040020000000000400400b0000000000080020000008000400200000000010200000000000110400000084000000200001000081000a00004102000000000400000000028000000000010018000000200500000000004802200000000000089000000000140000000000002400000000000200008240100001004000000400000800004000000002000020100008000001000000004000000080014000400000200010200000000000004000204006800000000000010004000040000008000002000000040000000000020

def blue : Nat := (2 ^ 2656 - 1) ^^^ red

theorem no_red_3ap : clear 2656 3 red = true := by
  decide +kernel

theorem no_blue_61ap : clear 2656 61 blue = true := by
  decide +kernel

theorem vdw_w2_3_61_gt_2656_cert :
    clear 2656 3 red = true ∧ clear 2656 61 blue = true :=
  ⟨no_red_3ap, no_blue_61ap⟩

end VdWCert_61_2656
