module

public import Ruler170.FocusPlain
public import Ruler170.FocusKeys

/-! La tabla puramente aritmética es la tabla ya certificada en todos
los índices, incluidos los que seleccionan la columna por defecto. -/

@[expose] public section
namespace Ruler170.Focus.Lite

theorem atCol_eq (k : ℕ) : atCol k = col k := by
  iterate 80
    cases k
    · rfl
    rename_i k
  rfl

end Ruler170.Focus.Lite
#print axioms Ruler170.Focus.Lite.atCol_eq
