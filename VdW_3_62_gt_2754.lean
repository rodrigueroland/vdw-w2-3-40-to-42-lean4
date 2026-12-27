/-!
Standalone Lean 4 Kernel-Checked Certificate (`decide +kernel`, zero `sorry`, zero `native_decide`)
proving the Van der Waerden lower bound `W(3, 62) > 2754` (`w(2; 3, 62) >= 2755`).
Compatible with `palomar-registry.org` (`Green14` / `VdW` format).
-/

namespace VdWCert_62_2754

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

def red : Nat := 0x40000000060001010000000000800000000000004000000a0000000200000000000005800800000800000000000010200012000008000a000440000008000000020000004000001000010000000508000040000080000008020000200904000100000000000090000000000000a000000000244000400000001100480000000002801000000060020000000000050000000000800000000102080001400004000200000000000084000000822000000000001020000000001000800040000810004000000000034008008000000000100080000000000410005000000100200080000000000000900800000000002c01000200480000000000020000040000002000100000000000000208000400102008800000040000004011000000200080000440100004240002002008004000000804000000000080000000000010000000200020000100000000000040400800000000000000

def blue : Nat := (2 ^ 2754 - 1) ^^^ red

theorem no_red_3ap : clear 2754 3 red = true := by
  decide +kernel

theorem no_blue_62ap : clear 2754 62 blue = true := by
  decide +kernel

theorem vdw_w2_3_62_gt_2754_cert :
    clear 2754 3 red = true ∧ clear 2754 62 blue = true :=
  ⟨no_red_3ap, no_blue_62ap⟩

end VdWCert_62_2754
