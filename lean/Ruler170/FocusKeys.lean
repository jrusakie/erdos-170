module

public import Ruler170.FocusHigh
public import Ruler170.FocusBank

/-! Banco comprobado. La prueba se elige junto a la tabla. -/

@[expose] public section
namespace Ruler170.Focus

def verified : ℕ → {t : Col // t.check = true}
  | 1 => ⟨col1,fit1⟩
  | 2 => ⟨col2,fit2⟩
  | 3 => ⟨col3,fit3⟩
  | 4 => ⟨col4,fit4⟩
  | 5 => ⟨col5,fit5⟩
  | 6 => ⟨col6,fit6⟩
  | 7 => ⟨col7,fit7⟩
  | 8 => ⟨col8,fit8⟩
  | 9 => ⟨col9,fit9⟩
  | 10 => ⟨col10,fit10⟩
  | 11 => ⟨col11,fit11⟩
  | 12 => ⟨col12,fit12⟩
  | 13 => ⟨col13,fit13⟩
  | 14 => ⟨col14,fit14⟩
  | 15 => ⟨col15,fit15⟩
  | 16 => ⟨col16,fit16⟩
  | 17 => ⟨col17,fit17⟩
  | 18 => ⟨col18,fit18⟩
  | 19 => ⟨col19,fit19⟩
  | 20 => ⟨col20,fit20⟩
  | 21 => ⟨col21,fit21⟩
  | 22 => ⟨col22,fit22⟩
  | 23 => ⟨col23,fit23⟩
  | 24 => ⟨col24,fit24⟩
  | 25 => ⟨col25,fit25⟩
  | 26 => ⟨col26,fit26⟩
  | 27 => ⟨col27,fit27⟩
  | 28 => ⟨col28,fit28⟩
  | 29 => ⟨col29,fit29⟩
  | 30 => ⟨col30,fit30⟩
  | 31 => ⟨col31,fit31⟩
  | 32 => ⟨col32,fit32⟩
  | 33 => ⟨col33,fit33⟩
  | 34 => ⟨col34,fit34⟩
  | 35 => ⟨col35,fit35⟩
  | 36 => ⟨col36,fit36⟩
  | 37 => ⟨col37,fit37⟩
  | 38 => ⟨col38,fit38⟩
  | 39 => ⟨col39,fit39⟩
  | 40 => ⟨col40,fit40⟩
  | 41 => ⟨col41,fit41⟩
  | 42 => ⟨col42,fit42⟩
  | 43 => ⟨col43,fit43⟩
  | 44 => ⟨col44,fit44⟩
  | 45 => ⟨col45,fit45⟩
  | 46 => ⟨col46,fit46⟩
  | 47 => ⟨col47,fit47⟩
  | 48 => ⟨col48,fit48⟩
  | 49 => ⟨col49,fit49⟩
  | 50 => ⟨col50,fit50⟩
  | 51 => ⟨col51,fit51⟩
  | 52 => ⟨col52,fit52⟩
  | 53 => ⟨col53,fit53⟩
  | 54 => ⟨col54,fit54⟩
  | 55 => ⟨col55,fit55⟩
  | 56 => ⟨col56,fit56⟩
  | 57 => ⟨col57,fit57⟩
  | 58 => ⟨col58,fit58⟩
  | 59 => ⟨col59,fit59⟩
  | 60 => ⟨col60,fit60⟩
  | 61 => ⟨col61,fit61⟩
  | 62 => ⟨col62,fit62⟩
  | 63 => ⟨col63,fit63⟩
  | 64 => ⟨col64,fit64⟩
  | 65 => ⟨col65,fit65⟩
  | 66 => ⟨col66,fit66⟩
  | 67 => ⟨col67,fit67⟩
  | 68 => ⟨col68,fit68⟩
  | 69 => ⟨col69,fit69⟩
  | 70 => ⟨col70,fit70⟩
  | 71 => ⟨col71,fit71⟩
  | 72 => ⟨col72,fit72⟩
  | 73 => ⟨col73,fit73⟩
  | 74 => ⟨col74,fit74⟩
  | 75 => ⟨col75,fit75⟩
  | 76 => ⟨col76,fit76⟩
  | 77 => ⟨col77,fit77⟩
  | 78 => ⟨col78,fit78⟩
  | 79 => ⟨col79,fit79⟩
  | _ => ⟨col80,fit80⟩

def col (k : ℕ) := (verified k).val

theorem col_ok (k : ℕ) : (col k).check = true := (verified k).property

end Ruler170.Focus
#print axioms Ruler170.Focus.col_ok
