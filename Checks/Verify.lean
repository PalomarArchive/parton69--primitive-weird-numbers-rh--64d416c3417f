module

public import Checks.Statement
public import RH470

@[expose] public section

/-! The proof has to inhabit the proposition elaborated before RH470 was imported. -/
set_option autoImplicit false
theorem Review470.verified : Review470.Claim :=
  fun rh => ⟨RH470.expanded rh, RH470.infinite rh⟩

#print Review470.verified
#print axioms Review470.verified
