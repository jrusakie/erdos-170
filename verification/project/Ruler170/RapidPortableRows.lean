module

public import Ruler170.RapidPortable
public import Ruler170.RapidCodec

/-! Equivalencia de las operaciones enteras y de los coeficientes del lector. -/

@[expose] public section
namespace Ruler170.Portable

theorem add_eq : add = Enclose.add := by
  funext u
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext v
    cases v with
    | nil => rfl
    | cons b v => rw [add,Enclose.add,ih]

theorem mul_eq : mul = Enclose.mul := rfl
theorem comb_eq : comb = Enclose.comb := by
  funext c a b p
  simp only [comb,Enclose.comb,add_eq,mul_eq]

theorem qpoly_eq : qpoly = Enclose.qpoly := by
  funext a b s
  simp only [qpoly,Enclose.qpoly,comb_eq]

theorem translate_eq : translate = Jets.translate := by
  funext t u
  induction u with
  | nil => rfl
  | cons a u ih => rw [translate,Jets.translate,comb_eq,ih]

theorem times_eq : times = Jets.times := by
  funext u
  induction u with
  | nil => rfl
  | cons a u ih =>
    funext v
    rw [times,Jets.times,add_eq,mul_eq,ih]

theorem encode_eq : encode = Rapid.encode := by
  funext u
  induction u with
  | nil => rfl
  | cons c u ih =>
    funext i
    rw [encode,Rapid.encode,ih]

theorem decode_eq : decode = Rapid.decode := by
  funext n u
  induction u with
  | nil => rfl
  | cons c u ih =>
    funext i
    rw [decode,Rapid.decode,ih]

theorem turn_eq : turn = Rapid.turn := by
  funext u
  induction u with
  | nil => rfl
  | cons c u ih => rw [turn,Rapid.turn,mul_eq,ih]

theorem collect_eq : collect = Rapid.collect := by
  funext a u
  induction u with
  | nil => rfl
  | cons c u ih => rw [collect,Rapid.collect,add_eq,ih]

theorem height_eq : height = Rapid.height := by
  funext u
  induction u with
  | nil => rfl
  | cons c u ih => rw [height,Rapid.height,ih]

theorem radius_eq : radius = Rapid.radius := by
  funext t u
  induction u with
  | nil => rfl
  | cons c u ih => rw [radius,Rapid.radius,ih]

theorem active_eq : active = Rapid.active := by
  funext k u
  induction u with
  | nil => rfl
  | cons c u ih => rw [active,Rapid.active,add_eq,ih]

theorem after_eq : after = Rapid.after := by
  funext k r u
  induction u with
  | nil => rfl
  | cons c u ih => rw [after,Rapid.after,ih]

theorem sampleRow_eq : sampleRow = Rapid.sampleRow := by
  funext k u
  induction u with
  | nil => rfl
  | cons c u ih => rw [sampleRow,Rapid.sampleRow,ih]

theorem Chart.allAt_eq : Chart.allAt = Rapid.Chart.allAt := by
  funext k u
  induction u with
  | nil => rfl
  | cons c u ih => rw [Chart.allAt,Rapid.Chart.allAt,ih]

theorem lift_eq : liftKnot = Rapid.liftKnot := by
  funext u
  rw [liftKnot,Rapid.liftKnot,encode_eq,translate_eq]

theorem lower_eq : lowerKnot = Rapid.lowerKnot := by
  funext n u
  rw [lowerKnot,Rapid.lowerKnot,decode_eq,translate_eq]

theorem union_eq : unionAt = Rapid.unionAt := by
  funext u
  rw [unionAt,Rapid.unionAt,collect_eq]

theorem pairs_eq : pairs = Rapid.pairs := by
  have E : multiply = Rapid.multiply := by
    funext u v
    rw [multiply,Rapid.multiply,times_eq]
  funext u v
  rw [pairs,Rapid.pairs,E]

theorem fits_eq : fits = Rapid.fits := by
  funext p z n
  induction n with
  | zero =>
    funext l r
    rw [fits,Rapid.fits,radius_eq,translate_eq]
  | succ n ih =>
    funext l r
    rw [fits,Rapid.fits,radius_eq,translate_eq,ih]

theorem inspect_eq : inspect = Rapid.inspect := by
  funext n u l r z
  simp only [inspect,Rapid.inspect,after_eq,active_eq,fits_eq]

theorem expand_eq : expand = Rapid.expand := by
  funext d n u
  induction u generalizing n with
  | nil => rfl
  | cons a u ih => rw [expand,Rapid.expand,ih]

theorem Codec.rows_eq : Codec.rows = Rapid.Codec.rows := by
  funext n l
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rcases l with _|⟨j,_|⟨i,u⟩⟩
    · rfl
    · rfl
    simp only [Codec.rows,Rapid.Codec.rows,ih]

theorem Codec.readSheet_eq : Codec.readSheet = Rapid.Codec.readSheet := by
  funext l
  cases l with
  | nil => rfl
  | cons n l => rw [Codec.readSheet,Rapid.Codec.readSheet,Codec.rows_eq]

end Ruler170.Portable
#print axioms Ruler170.Portable.inspect_eq
#print axioms Ruler170.Portable.Codec.readSheet_eq
