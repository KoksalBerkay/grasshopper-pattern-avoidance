import Std

/-!
A uniform ternary solution to Dębski, Pastwa and Węsek's Conjecture 26.
All indices are zero-based. The only import is Lean's standard library.
-/
namespace Grasshopper

/-! ## 1. A self-contained ternary square-free source -/

/-- The binary Thue--Morse word. -/
def bit : Nat → Bool
  | 0 => false
  | n+1 =>
      if (n+1) % 2 = 0 then bit ((n+1)/2) else !(bit ((n+1)/2))
termination_by n => n
decreasing_by all_goals omega

theorem bit_even (n : Nat) : bit (2*n) = bit n := by
  cases n with
  | zero => rfl
  | succ k =>
    rw [show 2*(k+1) = (2*k+1)+1 by omega, bit, ite_eq_left (by omega)]
    congr 1; omega

theorem bit_odd (n : Nat) : bit (2*n+1) = !(bit n) := by
  rw [bit, ite_eq_right (by omega), show (2*n+1)/2 = n by omega]

theorem even_change (n : Nat) (he : n % 2 = 0) : bit n ≠ bit (n+1) := by
  rw [show n = 2*(n/2) by omega, bit_even, bit_odd]
  cases bit (n/2) <;> decide

private theorem step_two (a b c : Bool) : a ≠ b → b ≠ c → a = c := by
  decide +revert

theorem odd_walk (k s : Nat)
    (h : ∀ i, i < 2*k+1 → bit (s+i) ≠ bit (s+i+1)) :
    bit s ≠ bit (s+(2*k+1)) := by
  induction k generalizing s with
  | zero => exact h 0 (by decide)
  | succ k ih =>
    have h2 := step_two _ _ _ (h 0 (by omega)) (h 1 (by omega))
    rw [show s+(2*(k+1)+1) = (s+2)+(2*k+1) by omega, show bit s = bit (s+2) from h2]
    apply ih
    intro i hi
    rw [show s+2+i = s+(i+2) by omega]
    exact h (i+2) (by omega)

/-- No two identical length-p blocks followed by a copy of their first bit. -/
theorem no_overlap (p s : Nat) (hp : p > 0)
    (h : ∀ i, i ≤ p → bit (s+i) = bit (s+p+i)) : False := by
  induction p using Nat.strongRecOn generalizing s with
  | ind p ih =>
    by_cases pe : p % 2 = 0
    · apply ih (p/2) (by omega) (s/2) (by omega)
      intro i hi
      have hh := h (2*i) (by omega)
      by_cases se : s % 2 = 0
      · rw [show s+2*i = 2*(s/2+i) by omega,
            show s+p+2*i = 2*(s/2+p/2+i) by omega, bit_even, bit_even] at hh
        exact hh
      · rw [show s+2*i = 2*(s/2+i)+1 by omega,
            show s+p+2*i = 2*(s/2+p/2+i)+1 by omega, bit_odd, bit_odd] at hh
        simpa using hh
    · have hp' : 2*(p/2)+1 = p := by omega
      have alt : ∀ i, i < 2*(p/2)+1 → bit (s+i) ≠ bit (s+i+1) := by
        intro i hi
        by_cases ie : (s+i)%2 = 0
        · exact even_change _ ie
        · rw [h i (by omega), Nat.add_assoc s i 1, h (i+1) (by omega)]
          exact even_change (s+p+i) (by omega)
      have hh := odd_walk (p/2) s alt
      rw [hp'] at hh
      exact hh (h 0 (by omega))

abbrev Letter := Fin 3

/-- Encode a fall, equality, or rise by 0, 1, or 2. -/
def edge (a b : Bool) : Letter :=
  if a = b then 1 else if a then 0 else 2

def source (n : Nat) : Letter := edge (bit n) (bit (n+1))

private theorem edge_rule (a b c d : Bool) :
    edge a b = edge c d → (a = c ∧ b = d) ∨ (a = b ∧ c = d) := by
  decide +revert

theorem source_free (s p : Nat) (hp : 0 < p)
    (h : ∀ i, i < p → source (s+i) = source (s+p+i)) : False := by
  have inv : ∀ i, i ≤ p →
      (bit (s+i) = bit (s+p+i) ∧ bit s = bit (s+p)) ∨
      (bit s ≠ bit (s+p) ∧ bit (s+i) = bit s ∧ bit (s+p+i) = bit (s+p)) := by
    intro i hi
    induction i with
    | zero =>
      by_cases e : bit s = bit (s+p)
      · exact .inl ⟨e, e⟩
      · exact .inr ⟨e, rfl, rfl⟩
    | succ i ih =>
      have he := edge_rule (bit (s+i)) (bit (s+i+1)) (bit (s+p+i)) (bit (s+p+i+1)) (h i hi)
      rw [← Nat.add_assoc, ← Nat.add_assoc (s+p)]
      rcases ih (by omega) with ⟨e,f⟩ | ⟨e,f,g⟩
      · rcases he with ⟨_,u⟩ | ⟨u,v⟩
        · exact .inl ⟨u,f⟩
        · exact .inl ⟨u.symm.trans (e.trans v),f⟩
      · rcases he with ⟨u,_⟩ | ⟨u,v⟩
        · exact False.elim (e (f.symm.trans (u.trans g)))
        · exact .inr ⟨e,u.symm.trans f,v.symm.trans g⟩
  have h0 : bit s = bit (s+p) := by
    rcases inv p (by omega) with ⟨_,e⟩ | ⟨_,e,_⟩
    · exact e
    · exact e.symm
  apply no_overlap p s hp
  intro i hi
  exact ((inv i hi).resolve_right (fun k => k.1 h0)).1

theorem source_adj (n : Nat) : source n ≠ source (n+1) := by
  intro e
  apply source_free n 1 (by decide)
  intro i hi
  rw [show i = 0 by omega]
  exact e

/-! ## 2. Run contraction -/

variable {α : Type} [DecidableEq α]

/-- Delete all but one copy of each maximal constant run. -/
def pack : List α → List α
  | [] => []
  | [a] => [a]
  | a::b::t => if a = b then pack (b::t) else a :: pack (b::t)

theorem pack_cons (a : α) (t : List α) :
    pack (a::t) = if t.head? = some a then pack t else a :: pack t := by
  cases t with
  | nil => simp [pack]
  | cons b t =>
    rw [pack]
    simp only [List.head?_cons, Option.some.injEq, eq_comm (a := b)]

@[simp] theorem pack_head (w : List α) : (pack w).head? = w.head? := by
  induction w with
  | nil => rfl
  | cons a t ih => rw [pack_cons]; split <;> simp_all

@[simp] theorem pack_nil (w : List α) : pack w = [] ↔ w = [] := by
  constructor
  · intro h
    have := pack_head w
    rw [h] at this
    simpa using this.symm
  · rintro rfl; rfl

theorem pack_r (u v : List α) : pack (u ++ pack v) = pack (u ++ v) := by
  have aux : ∀ l : List α, pack (pack l) = pack l := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      rw [pack_cons]
      split
      · exact ih
      · rename_i h; rw [pack_cons, pack_head, ite_eq_right h, ih]
  induction u with
  | nil => exact aux v
  | cons a t ih =>
    rw [List.cons_append, List.cons_append, pack_cons, pack_cons, ih]
    cases t <;> simp

theorem pack_l (u v : List α) : pack (pack u ++ v) = pack (u ++ v) := by
  induction u with
  | nil => rfl
  | cons a t ih =>
    rw [pack_cons, List.cons_append]
    cases t with
    | nil => rfl
    | cons b t =>
      by_cases e : b = a
      · subst b
        simp only [List.head?_cons, ↓reduceIte]
        rw [ih, List.cons_append, pack, ite_eq_left rfl]
      · simp only [List.head?_cons, Option.some.injEq, ite_eq_right e, List.cons_append]
        rw [pack_cons, List.head?_append, pack_head, pack_cons (t := b :: (t ++ v))]
        simp only [List.head?_cons, Option.some_or, Option.some.injEq, ite_eq_right e]
        rw [ih]; rfl

theorem pack_congr {u u' v v' : List α}
    (hu : pack u = pack u') (hv : pack v = pack v') :
    pack (u ++ v) = pack (u' ++ v') := by
  rw [← pack_l, ← pack_r, hu, hv, pack_r, pack_l]

/-- A boundary between two words erases either nothing or one last letter. -/
theorem pack_append (u v : List α) :
    pack (u ++ v) = pack u ++ pack v ∨
    ∃ r a, pack u = r ++ [a] ∧ pack (u ++ v) = r ++ pack v := by
  induction u with
  | nil => exact .inl rfl
  | cons a t ih =>
    cases t with
    | nil =>
      rw [List.cons_append, List.nil_append, pack_cons]
      split
      · exact .inr ⟨[], a, rfl, rfl⟩
      · exact .inl rfl
    | cons b t =>
      rw [List.cons_append, List.cons_append, pack, pack.eq_3 a b t]
      split
      · exact ih
      · rcases ih with h | ⟨r,z,h,h'⟩
        · exact .inl (congrArg (List.cons a) h)
        · exact .inr ⟨a::r,z,congrArg (List.cons a) h,congrArg (List.cons a) h'⟩

/-- A word whose contraction has at most one letter is monochromatic. -/
def Mono (w : List α) : Prop := ∀ a ∈ w, ∀ b ∈ w, a = b

theorem pack_mem (x : α) (w : List α) : x ∈ pack w ↔ x ∈ w := by
  induction w with
  | nil => simp [pack]
  | cons a t ih =>
    rw [pack_cons]
    split
    · rename_i e; cases t with
      | nil => simp at e
      | cons b t =>
        simp only [List.head?_cons, Option.some.injEq] at e
        subst b; rw [ih]; simp only [List.mem_cons]; simp
    · simp [ih]

theorem mono_iff (w : List α) : Mono w ↔ (pack w).length ≤ 1 := by
  constructor
  · intro h
    induction w with
    | nil => simp [pack]
    | cons a t ih =>
      cases t with
      | nil => simp [pack]
      | cons b t =>
        rw [pack, ite_eq_left (h a (by simp) b (by simp))]
        exact ih (fun x hx y hy => h x (by simp [hx]) y (by simp [hy]))
  · intro h a ha b hb
    rw [← pack_mem] at ha hb
    cases e : pack w with
    | nil => simp [e] at ha
    | cons c t => cases t <;> simp [e] at ha hb h; exact ha.trans hb.symm

/-! ## 3. What a bounded-jump reader sees -/

/-- Replace each symbol of the source by a block of j equal symbols. -/
def stretch (j i : Nat) : Letter := source (i / j)

/-- Each step is strictly positive and at most j. -/
def Hops (j : Nat) : List Nat → Prop
  | [] => True
  | [_] => True
  | s::t::r => s < t ∧ t ≤ s+j ∧ Hops j (t::r)

/-- The chosen index list reads the given word in the infinite stretched text. -/
def Read (j : Nat) (w : List Letter) : Prop :=
  ∃ path : List Nat, Hops j path ∧ path.map (stretch j) = w

def Aligned (s : Nat) (w : List Letter) : Prop :=
  ∀ i (hi : i < w.length), w[i] = source (s+i)

theorem Aligned.cons {w : List Letter} {s : Nat} (h : Aligned (s+1) w) :
    Aligned s (source s :: w) := by
  intro i hi
  cases i with
  | zero => rfl
  | succ i =>
    have hh := h i (by simpa using hi)
    rw [List.getElem_cons_succ, hh, show s+1+i = s+i.succ by omega]

theorem Aligned.no_square {s : Nat} {u r : List Letter}
    (h : Aligned s (u ++ u ++ r)) : u = [] := by
  by_cases e : u = []
  · exact e
  · have hp := List.length_pos_iff.mpr e
    exfalso
    apply source_free s u.length hp
    intro i hi
    have hu : i < (u ++ u).length := by simp; omega
    have hv : u.length + i < (u ++ u).length := by simp; omega
    have ha := h i (by simp; omega)
    have hb := h (u.length+i) (by simp; omega)
    rw [List.getElem_append_left hu, List.getElem_append_left hi] at ha
    rw [List.getElem_append_left hv, List.getElem_append_right (Nat.le_add_right _ _)] at hb
    simp only [Nat.add_sub_cancel_left, ← Nat.add_assoc] at hb
    exact ha.symm.trans hb

theorem Aligned.square_bound {s : Nat} {u : List Letter}
    (h : Aligned s (pack (u ++ u))) : (pack (u ++ u)).length ≤ 1 := by
  rcases pack_append u u with h1 | ⟨r,a,hr,h2⟩
  · rw [h1] at h ⊢
    have e : pack u = [] := Aligned.no_square (r := []) (by simpa using h)
    simp [e]
  · rw [h2,hr,← List.append_assoc] at h ⊢
    have e := h.no_square
    simp [e]

private theorem div_mono {j x y : Nat} (hj : 0 < j) (h : x ≤ y) : x/j ≤ y/j :=
  (Nat.le_div_iff_mul_le hj).mpr (Nat.le_trans (Nat.div_mul_le_self x j) h)

/-- The invariant retains the initial offset, accounting even for partial blocks. -/
theorem read_tail {j : Nat} (hj : 0 < j) (s : Nat) (t : List Nat)
    (h : Hops j (s::t)) :
    Aligned (s/j) (pack ((s::t).map (stretch j))) ∧
    (s::t).length + s%j ≤ j * (pack ((s::t).map (stretch j))).length := by
  induction t generalizing s with
  | nil =>
    constructor
    · intro i hi
      simp only [List.map_cons, List.map_nil, pack, List.length_cons, List.length_nil] at hi
      have ei : i = 0 := by omega
      subst i; rfl
    · have hlt := Nat.mod_lt s hj
      simp only [List.map_cons, List.map_nil, pack, List.length_cons, List.length_nil]
      omega
  | cons t r ih =>
    rw [Hops] at h
    obtain ⟨hst,htu,ht⟩ := h
    obtain ⟨ha,hb⟩ := ih t ht
    have lo := div_mono hj (Nat.le_of_lt hst)
    have up := div_mono hj htu
    rw [Nat.add_div_right s hj] at up
    rw [List.map_cons, List.map_cons, pack]
    by_cases e : s/j = t/j
    · have eq : stretch j s = stretch j t := congrArg source e
      rw [ite_eq_left eq,e]
      refine ⟨ha, ?_⟩
      have hs := Nat.div_add_mod s j
      have ht' := Nat.div_add_mod t j
      rw [e] at hs
      rw [List.length_cons]
      rw [List.map_cons] at hb
      omega
    · have eq : t/j = s/j+1 := by omega
      have neq : stretch j s ≠ stretch j t := by
        unfold stretch; rw [eq]; exact source_adj _
      rw [ite_eq_right neq]
      rw [eq] at ha
      refine ⟨ha.cons, ?_⟩
      rw [List.map_cons] at hb
      simp only [List.length_cons, Nat.mul_succ] at hb ⊢
      have hlt := Nat.mod_lt s hj
      omega

theorem Read.bounds {j : Nat} (hj : 0 < j) {w : List Letter} (h : Read j w) :
    (∃ s, Aligned s (pack w)) ∧ w.length ≤ j * (pack w).length := by
  obtain ⟨p,hp,rfl⟩ := h
  cases p with
  | nil => exact ⟨⟨0,fun _ hi => by simp [pack] at hi⟩, Nat.zero_le _⟩
  | cons s t =>
    obtain ⟨ha,hb⟩ := read_tail hj s t hp
    rw [List.length_map]; exact ⟨⟨_,ha⟩, Nat.le_trans (Nat.le_add_right _ _) hb⟩

theorem Read.mono_bound {j : Nat} (hj : 0 < j) {w : List Letter} (h : Read j w)
    (hm : Mono w) : w.length ≤ j := by
  have hk := Nat.mul_le_mul_left j ((mono_iff w).mp hm)
  rw [Nat.mul_one] at hk
  exact Nat.le_trans (h.bounds hj).2 hk

/-- The version for equal contractions, not just literal squares. -/
theorem Read.square_mono {j : Nat} (hj : 0 < j) {w u : List Letter} (h : Read j w)
    (e : pack w = pack (u ++ u)) : Mono w := by
  obtain ⟨s,hs⟩ := (h.bounds hj).1
  rw [mono_iff, e]
  rw [e] at hs
  exact hs.square_bound

theorem Hops.split {j : Nat} (u v : List Nat) (h : Hops j (u ++ v)) :
    Hops j u ∧ Hops j v := by
  induction u with
  | nil => exact ⟨by trivial, h⟩
  | cons a t ih =>
    cases t with
    | nil =>
      cases v with
      | nil => exact ⟨by trivial, by trivial⟩
      | cons b r => exact ⟨by trivial, h.2.2⟩
    | cons b r =>
      have g := ih h.2.2
      exact ⟨⟨h.1,h.2.1,g.1⟩, g.2⟩

theorem Read.split {j : Nat} {u v : List Letter} (h : Read j (u ++ v)) :
    Read j u ∧ Read j v := by
  obtain ⟨p,hp,he⟩ := h
  obtain ⟨l,r,rfl,hl,hr⟩ := List.map_eq_append_iff.mp he
  have g := Hops.split _ _ hp
  exact ⟨⟨l,g.1,hl⟩,⟨r,g.2,hr⟩⟩

/-! ## 4. Two-variable patterns -/

abbrev Subst := Bool → List Letter

/-- Substitution by nonempty words, extended by concatenation. -/
def Nonerasing (f : Subst) : Prop := ∀ b, f b ≠ []

theorem Nonerasing.length_le {f : Subst} (hf : Nonerasing f) (p : List Bool) :
    p.length ≤ (p.flatMap f).length := by
  induction p with
  | nil => simp
  | cons a t ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    have := List.length_pos_iff.mpr (hf a)
    omega

/-- A run of n copies of the variable a. -/
def block (f : Subst) (a : Bool) (n : Nat) : List Letter :=
  (List.replicate n a).flatMap f

@[simp] theorem mem_block {f : Subst} {a : Bool} {n : Nat} {x : Letter} :
    x ∈ block f a n ↔ n ≠ 0 ∧ x ∈ f a := by
  cases a <;> simp [block,List.mem_flatMap]

private theorem mono_pack_eq {u v : List Letter} (hu : Mono u)
    (he : ∀ a, a ∈ u ↔ a ∈ v) : pack u = pack v := by
  have hv : Mono v := fun x hx y hy => hu x ((he x).mpr hx) y ((he y).mpr hy)
  have bu := (mono_iff u).mp hu
  have bv := (mono_iff v).mp hv
  have hm : ∀ a, a ∈ pack u ↔ a ∈ pack v := by
    intro a; rw [pack_mem, pack_mem, he]
  cases eu : pack u with
  | nil =>
    rw [eu] at hm
    cases ev : pack v with
    | nil => rfl
    | cons b t =>
      have hh := hm b
      simp [ev] at hh
  | cons a r =>
    have hh := hm a
    rw [eu] at hh bu
    have hr : r = [] := by simpa using bu
    subst r
    cases ev : pack v with
    | nil => simp [ev] at hh
    | cons b t =>
      rw [ev] at bv hh
      have ht : t = [] := by simpa using bv
      subst t
      simp at hh
      rw [hh]

theorem Read.run_bound {j : Nat} (hj : 0 < j) {f : Subst} (hf : Nonerasing f)
    {a : Bool} {n : Nat} (h : Read j (block f a n)) :
    n ≤ j ∧ (n ≠ 0 → pack (block f a n) = pack (f a)) := by
  cases n with
  | zero => simp
  | succ n =>
    cases n with
    | zero => exact ⟨hj,fun _ => by simp [block]⟩
    | succ n =>
      have hs : Read j (f a ++ f a) := by
        have h' := h
        unfold block at h'
        rw [List.replicate_succ,List.replicate_succ,List.flatMap_cons,
            List.flatMap_cons,← List.append_assoc] at h'
        exact h'.split.1
      have hu := hs.square_mono hj (u := f a) rfl
      have hm : Mono (block f a (n+1+1)) := by
        intro x hx y hy
        exact hu x (List.mem_append_left _ (mem_block.mp hx).2)
                 y (List.mem_append_left _ (mem_block.mp hy).2)
      have hl := hf.length_le (List.replicate (n+1+1) a)
      rw [List.length_replicate] at hl
      exact ⟨Nat.le_trans hl (h.mono_bound hj hm), fun _ =>
        mono_pack_eq hm (fun x => by simp)⟩

private theorem peel (a : Bool) (p : List Bool) :
    ∃ n r, p = List.replicate n a ++ r ∧ (r = [] ∨ ∃ t, r = (!a)::t) := by
  induction p with
  | nil => exact ⟨0, [], rfl, .inl rfl⟩
  | cons b r ih =>
    by_cases e : b = a
    · obtain ⟨n,t,he,ht⟩ := ih
      subst b; subst r
      exact ⟨n+1,t,by rw [List.replicate_succ,List.cons_append],ht⟩
    · have he : b = !a := by cases b <;> cases a <;> simp_all
      exact ⟨0,b::r,rfl,.inr ⟨r,by rw [he]⟩⟩

private theorem three_runs (p : List Bool) :
    ∃ (a : Bool) (n m k : Nat) (r : List Bool),
      p = List.replicate n a ++ (List.replicate m (!a) ++ (List.replicate k a ++ r)) ∧
      (r = [] ∨ (n ≠ 0 ∧ m ≠ 0 ∧ k ≠ 0 ∧ ∃ t, r = (!a)::t)) := by
  cases p with
  | nil => exact ⟨false,0,0,0,[],rfl,.inl rfl⟩
  | cons a p =>
    obtain ⟨n,r,rfl,hr⟩ := peel a p
    rcases hr with he | ⟨q,he⟩
    · subst r
      exact ⟨a,n+1,0,0,[],by simp [List.replicate_succ],.inl rfl⟩
    · subst r
      obtain ⟨m,r,rfl,hr⟩ := peel (!a) q
      rcases hr with he | ⟨q,he⟩
      · subst r
        exact ⟨a,n+1,m+1,0,[],by simp [List.replicate_succ],.inl rfl⟩
      · rw [Bool.not_not] at he
        subst r
        obtain ⟨k,r,rfl,hr⟩ := peel a q
        refine ⟨a,n+1,m+1,k+1,r,by simp [List.replicate_succ],?_⟩
        rcases hr with he | ht
        · exact .inl he
        · exact .inr ⟨by omega,by omega,by omega,ht⟩

/-- Four runs start with a contracted square; the special case where the
    two variables both encode a single repeated symbol is handled as well. -/
theorem pattern_bound (j : Nat) (hj : 0 < j) (p : List Bool) (f : Subst)
    (hf : Nonerasing f) (h : Read j (p.flatMap f)) :
    p.length ≤ 3*j := by
  obtain ⟨a,n,m,k,r,he,hr⟩ := three_runs p
  have hh := h
  rw [he, List.flatMap_append, List.flatMap_append, List.flatMap_append] at hh
  change Read j (block f a n ++ (block f (!a) m ++ (block f a k ++ r.flatMap f))) at hh
  obtain ⟨bn,brest⟩ := hh.split
  obtain ⟨bm,brest⟩ := brest.split
  obtain ⟨bk,_⟩ := brest.split
  obtain ⟨hn,en⟩ := bn.run_bound hj hf
  obtain ⟨hm,em⟩ := bm.run_bound hj hf
  obtain ⟨hk,ek⟩ := bk.run_bound hj hf
  rcases hr with er | ⟨n0,m0,k0,t,er⟩
  · rw [he,er]
    simp only [List.length_append, List.length_replicate, List.length_nil]
    omega
  · rw [er,List.flatMap_cons,← List.append_assoc,← List.append_assoc,
        ← List.append_assoc] at hh
    have pref := hh.split.1
    have hm' : Mono (block f a n ++ block f (!a) m ++ block f a k ++ f (!a)) := by
      apply Read.square_mono hj pref (u := f a ++ f (!a))
      rw [List.append_assoc (block f a n ++ block f (!a) m)]
      exact pack_congr (pack_congr (en n0) (em m0)) (pack_congr (ek k0) rfl)
    have hsub : ∀ x ∈ p.flatMap f,
        x ∈ block f a n ++ block f (!a) m ++ block f a k ++ f (!a) := by
      intro x hx
      obtain ⟨b,_,hxb⟩ := List.mem_flatMap.mp hx
      by_cases e : b = a
      · subst b; simp [hxb,n0]
      · have hb : b = !a := by cases b <;> cases a <;> simp_all
        rw [hb] at hxb; simp [hxb]
    have hall : Mono (p.flatMap f) := fun x hx y hy => hm' x (hsub x hx) y (hsub y hy)
    exact Nat.le_trans (hf.length_le p) (Nat.le_trans (h.mono_bound hj hall) (by omega))

/-! ## 5. Infinite and finite forms of Conjecture 26 -/

/-- A two-variable pattern occurs with allowed jumps in the given infinite text. -/
def Occurs (j : Nat) (p : List Bool) (text : Nat → Letter) : Prop :=
  ∃ f : Subst, Nonerasing f ∧ ∃ path : List Nat,
    Hops j path ∧ path.map text = p.flatMap f

/-- A single text works simultaneously for every sufficiently long pattern. -/
theorem infinite_solution (j : Nat) (hj : 0 < j) :
    ∃ text : Nat → Letter, ∀ p : List Bool, 3*j + 1 ≤ p.length → ¬ Occurs j p text := by
  refine ⟨stretch j, ?_⟩
  rintro p hp ⟨f,hf,h⟩
  have b := pattern_bound j hj p f hf h
  omega

/-- A finite occurrence. Every chosen position must lie in the text, so
    the default in the map is never used. -/
def OccursFinite (j : Nat) (p : List Bool) (w : List Letter) : Prop :=
  ∃ f : Subst, Nonerasing f ∧ ∃ path : List Nat, Hops j path ∧
    (∀ i ∈ path, i < w.length) ∧
    path.map (fun i => w[i]?.getD 0) = p.flatMap f

theorem finite_solution (j : Nat) (hj : 0 < j) (n : Nat) :
    ∃ w : List Letter, w.length = n ∧
      ∀ p : List Bool, 3*j + 1 ≤ p.length → ¬ OccursFinite j p w := by
  obtain ⟨text,ht⟩ := infinite_solution j hj
  let w := (List.range n).map text
  refine ⟨w, by simp [w], ?_⟩
  rintro p hp ⟨f,hf,path,hh,hb,hm⟩
  apply ht p hp
  refine ⟨f,hf,path,hh,?_⟩
  rw [← hm]
  apply List.map_congr_left
  intro i hi
  rw [List.getElem?_eq_getElem (hb i hi)]
  simp [w]

/-- Dębski, Pastwa & Węsek (2016), Conjecture 26.
    Bool encodes the two variables and Letter = Fin 3 the three colors. -/
theorem conjecture_26 :
    ∀ j : Nat, 0 < j → ∃ c : Nat,
      ∀ p : List Bool, c ≤ p.length →
        ∀ n : Nat, ∃ w : List (Fin 3), w.length = n ∧ ¬ OccursFinite j p w := by
  intro j hj
  refine ⟨3*j+1, ?_⟩
  intro p hp n
  obtain ⟨w,hw,ha⟩ := finite_solution j hj n
  exact ⟨w,hw,ha p hp⟩


/-! ## 6. Sharpness for this particular family of texts -/

private theorem unit_steps {j : Nat} (hj : 0 < j) (s n : Nat) :
    Hops j (List.range' s n) := by
  induction n generalizing s with
  | zero => trivial
  | succ n ih =>
    cases n with
    | zero => trivial
    | succ n =>
      rw [List.range'_succ,List.range'_succ,Hops]
      exact ⟨by omega,by omega,ih (s+1)⟩

private theorem color_block (j k : Nat) :
    (List.range' (k*j) j).map (stretch j) = List.replicate j (source k) := by
  apply List.eq_replicate_iff.mpr
  refine ⟨by simp, ?_⟩
  intro b hb
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hb
  obtain ⟨i,hi,rfl⟩ := List.mem_range'.mp hx
  unfold stretch
  rw [Nat.div_eq_of_lt_le (k := k) (by omega) (by rw [Nat.add_mul]; omega)]

/-- The factor 020 in the source realizes a length-3j pattern without any
    skips. This is a lower bound for this construction, not for all texts. -/
theorem sharp_here (j : Nat) (hj : 0 < j) :
    ∃ p : List Bool, p.length = 3*j ∧ Occurs j p (stretch j) := by
  let e : Bool → Letter := fun b => if b then 2 else 0
  let p := List.replicate j false ++ List.replicate j true ++ List.replicate j false
  refine ⟨p, by simp [p]; omega, fun b => [e b], fun _ => by simp,
    List.range' (2*j) (j+j+j), unit_steps hj _ _, ?_⟩
  rw [← List.map_eq_flatMap, ← List.range'_append, ← List.range'_append,
      show 2*j + 1*j = 3*j by omega, show 2*j + 1*(j+j) = 4*j by omega]
  have b1 : bit 1 = true := by rw [bit_odd 0, bit]; rfl
  have b2 : bit 2 = true := (bit_even 1).trans b1
  have b3 : bit 3 = false := by rw [bit_odd 1, b1]; rfl
  have b4 : bit 4 = true := (bit_even 2).trans b2
  have b5 : bit 5 = false := by rw [bit_odd 2, b2]; rfl
  have e2 : source 2 = 0 := by change edge (bit 2) (bit 3) = 0; rw [b2, b3]; decide
  have e3 : source 3 = 2 := by change edge (bit 3) (bit 4) = 2; rw [b3, b4]; decide
  have e4 : source 4 = 0 := by change edge (bit 4) (bit 5) = 0; rw [b4, b5]; decide
  simp only [p,List.map_append,List.map_replicate,color_block,e2,e3,e4]
  rfl

#print axioms source_free
#print axioms pattern_bound
#print axioms infinite_solution
#print axioms finite_solution
#print axioms conjecture_26
#print axioms sharp_here

end Grasshopper
