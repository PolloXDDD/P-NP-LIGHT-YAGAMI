import Lean

/-!
# Integración del método tautológico — versión 2

Módulos originales: TautologicalMethod, Reconstruccion, LightAnalysis.
Módulos incorporados: Redes, Sistemas (incluido Sistemas.Prueba).
El módulo Reconstruccion de las dos fuentes es idéntico y aparece una vez.
Se mantiene import Lean, que incluye Init; no se requiere Mathlib.
Las pruebas se conservan tal como fueron entregadas; no se ha ejecutado Lean
para verificar su compilación conjunta. Los objetivos abiertos siguen abiertos.
La clasificación de Redes usa grafos simples signados; identificar estos con
la representación de CNF de LightAnalysis exige hipótesis adicionales.
-/

/-!
# Método tautológico y propuesta de Light

Archivo autocontenido: incorpora íntegramente los dos módulos anteriores
(excepto sus importaciones redundantes) y un análisis formal independiente.
La descripción de Light no contiene una gramática concreta, su algoritmo de
selección ni la prueba de compresión lineal. No se postulan esos resultados.
Las proposiciones de investigación al final son objetivos, no axiomas.
-/

/-!
# Método tautológico: reconstrucción mediante restricciones semánticas

Formalización del método abstracto descrito en el texto del usuario.
Las interpretaciones compatibles se mantienen como un único predicado.
Las restricciones conjuntas conservan las correlaciones entre componentes.

Este archivo no implementa un analizador SAT ni demuestra P = NP.
No se postula la existencia de una interpretación de una especificación.
- InhabitedSpec exige explícitamente una interpretación testigo.
- Agreement expresa coincidencia, no corrección.
- Correct expresa corrección respecto de una especificación independiente.

Solo usa Lean 4 básico; no requiere Mathlib.
-/

namespace TautologicalMethod

universe u v w z

/-- Un componente abstracto se representa por un predicado de admisibilidad. -/
abbrev Component (A : Type u) := A → Prop

/-- Todas las interpretaciones que satisfacen todas las restricciones. -/
def reconstruct {A : Type u} {I : Type v}
    (R : I → A → Prop) : Component A :=
  fun a => ∀ i, R i a

/-- Una restricción adicional refina el componente. -/
def refineBy {A : Type u} (S Q : Component A) : Component A :=
  fun a => S a ∧ Q a

/-- Toda interpretación de S también es una interpretación de T. -/
def Refines {A : Type u} (S T : Component A) : Prop :=
  ∀ a, S a → T a

/-- Existe al menos una interpretación admisible. -/
def InhabitedSpec {A : Type u} (S : Component A) : Prop :=
  ∃ a, S a

/-- Una propiedad común a todas las interpretaciones. -/
def Common {A : Type u} (S Q : Component A) : Prop :=
  ∀ a, S a → Q a

theorem reconstruct_elim {A : Type u} {I : Type v}
    (R : I → A → Prop) (a : A) (h : reconstruct R a) (i : I) :
    R i a := h i

theorem reconstruct_intro {A : Type u} {I : Type v}
    (R : I → A → Prop) (a : A) (h : ∀ i, R i a) :
    reconstruct R a := h

theorem reconstruct_greatest {A : Type u} {I : Type v}
    (R : I → A → Prop) (S : Component A)
    (h : ∀ i, Refines S (R i)) : Refines S (reconstruct R) := by
  intro a ha i
  exact h i a ha

theorem refinement_refl {A : Type u} (S : Component A) : Refines S S := by
  intro a ha
  exact ha

theorem refinement_trans {A : Type u} {S T U : Component A}
    (hST : Refines S T) (hTU : Refines T U) : Refines S U := by
  intro a ha
  exact hTU a (hST a ha)

theorem refinement_preserves_common {A : Type u} {S T Q : Component A}
    (hST : Refines S T) (hQ : Common T Q) : Common S Q := by
  intro a ha
  exact hQ a (hST a ha)

theorem refinement_preserves_existence_upward {A : Type u}
    {S T : Component A} (hST : Refines S T) (hS : InhabitedSpec S) :
    InhabitedSpec T := by
  obtain ⟨a, ha⟩ := hS
  exact ⟨a, hST a ha⟩

theorem add_constraint_refines {A : Type u} (S Q : Component A) :
    Refines (refineBy S Q) S := by
  intro a ha
  exact ha.1

theorem add_constraint_common {A : Type u} (S Q : Component A) :
    Common (refineBy S Q) Q := by
  intro a ha
  exact ha.2

theorem add_constraint_idempotent {A : Type u} (S Q : Component A)
    (a : A) : refineBy (refineBy S Q) Q a ↔ refineBy S Q a := by
  constructor
  · intro h
    exact h.1
  · intro h
    exact ⟨h, h.2⟩

theorem add_constraints_commute {A : Type u} (S Q R : Component A)
    (a : A) : refineBy (refineBy S Q) R a ↔ refineBy (refineBy S R) Q a := by
  constructor
  · intro h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩
  · intro h
    exact ⟨⟨h.1.1, h.2⟩, h.1.2⟩

/-- Una especificación vacía implica cualquier propiedad común (vacuidad). -/
theorem empty_common {A : Type u} (S Q : Component A)
    (h : ¬ InhabitedSpec S) : Common S Q := by
  intro a ha
  exact False.elim (h ⟨a, ha⟩)

/-! ## Componentes relacionados y reconstrucción recursiva -/

/-- Conservar las interpretaciones conjuntas, no solo sus proyecciones. -/
def joint {A : Type u} {B : Type v}
    (S : Component A) (T : Component B) (R : A → B → Prop) :
    Component (A × B) :=
  fun p => S p.1 ∧ T p.2 ∧ R p.1 p.2

def projectLeft {A : Type u} {B : Type v} (J : Component (A × B)) :
    Component A := fun a => ∃ b, J (a, b)

def projectRight {A : Type u} {B : Type v} (J : Component (A × B)) :
    Component B := fun b => ∃ a, J (a, b)

theorem projection_left_refines {A : Type u} {B : Type v}
    (S : Component A) (T : Component B) (R : A → B → Prop) :
    Refines (projectLeft (joint S T R)) S := by
  intro a h
  obtain ⟨b, hb⟩ := h
  exact hb.1

theorem projection_right_refines {A : Type u} {B : Type v}
    (S : Component A) (T : Component B) (R : A → B → Prop) :
    Refines (projectRight (joint S T R)) T := by
  intro b h
  obtain ⟨a, ha⟩ := h
  exact ha.2.1

theorem joint_witness {A : Type u} {B : Type v}
    {S : Component A} {T : Component B} {R : A → B → Prop}
    {a : A} {b : B} (ha : S a) (hb : T b) (hr : R a b) :
    InhabitedSpec (joint S T R) :=
  ⟨(a, b), ha, hb, hr⟩

/-- Descomposición abstracta mediante un mapa hacia subcomponentes. -/
def pullback {A : Type u} {B : Type v} (f : A → B) (T : Component B) :
    Component A := fun a => T (f a)

theorem nested_constraints {A : Type u} {B : Type v} {C : Type w}
    (f : A → B) (g : B → C) (T : Component C) (a : A) :
    pullback f (pullback g T) a ↔ pullback (fun x => g (f x)) T a :=
  Iff.rfl

/-- Ejemplo: proyecciones compatibles por separado pueden ser incompatibles juntas. -/
def diagonalBool : Component (Bool × Bool) := fun p => p.1 = p.2

theorem projections_lose_correlation :
    projectLeft diagonalBool true ∧ projectRight diagonalBool false ∧
      ¬ diagonalBool (true, false) := by
  refine ⟨⟨true, rfl⟩, ⟨false, rfl⟩, ?_⟩
  intro h
  change true = false at h
  cases h

/-! ## Semántica de interpretaciones -/

/-- Imagen relacional: todas las salidas posibles para una entrada. -/
def Possible {A : Type u} {X : Type v} {Y : Type w}
    (S : Component A) (eval : A → X → Y) (x : X) : Component Y :=
  fun y => ∃ a, S a ∧ eval a x = y

/-- Las interpretaciones coinciden en una entrada dada. -/
def Agreement {A : Type u} {X : Type v} {Y : Type w}
    (S : Component A) (eval : A → X → Y) (x : X) : Prop :=
  ∀ a b, S a → S b → eval a x = eval b x

/-- Hay exactamente una salida posible, y existe un testigo. -/
def Determinate {A : Type u} {X : Type v} {Y : Type w}
    (S : Component A) (eval : A → X → Y) (x : X) : Prop :=
  ∃ y, Possible S eval x y ∧ ∀ z, Possible S eval x z → z = y

/-- Corrección frente a una relación independiente de la reconstrucción. -/
def Correct {A : Type u} {X : Type v} {Y : Type w}
    (S : Component A) (eval : A → X → Y) (spec : X → Y → Prop) : Prop :=
  ∀ a, S a → ∀ x, spec x (eval a x)

theorem agreement_and_existence_iff_determinate
    {A : Type u} {X : Type v} {Y : Type w}
    (S : Component A) (eval : A → X → Y) (x : X) :
    (InhabitedSpec S ∧ Agreement S eval x) ↔ Determinate S eval x := by
  constructor
  · intro h
    obtain ⟨a, ha⟩ := h.1
    refine ⟨eval a x, ⟨a, ha, rfl⟩, ?_⟩
    intro y hy
    obtain ⟨b, hb, he⟩ := hy
    exact he.symm.trans (h.2 b a hb ha)
  · intro h
    obtain ⟨y, hy, hu⟩ := h
    obtain ⟨a, ha, _⟩ := hy
    refine ⟨⟨a, ha⟩, ?_⟩
    intro b c hb hc
    exact (hu (eval b x) ⟨b, hb, rfl⟩).trans
      (hu (eval c x) ⟨c, hc, rfl⟩).symm

theorem possible_refines {A : Type u} {X : Type v} {Y : Type w}
    {S T : Component A} (h : Refines S T) (eval : A → X → Y) (x : X) :
    Refines (Possible S eval x) (Possible T eval x) := by
  intro y hy
  obtain ⟨a, ha, he⟩ := hy
  exact ⟨a, h a ha, he⟩

theorem possible_correct {A : Type u} {X : Type v} {Y : Type w}
    {S : Component A} {eval : A → X → Y} {spec : X → Y → Prop}
    (h : Correct S eval spec) (x : X) (y : Y)
    (hy : Possible S eval x y) : spec x y := by
  obtain ⟨a, ha, he⟩ := hy
  exact he ▸ h a ha x

/-- La coincidencia de interpretaciones no implica su corrección. -/
theorem agreement_not_correct_example :
    Agreement (fun _ : Unit => True) (fun (_ : Unit) (_ : Unit) => false) () ∧
    ¬ Correct (fun _ : Unit => True)
      (fun (_ : Unit) (_ : Unit) => false) (fun _ y => y = true) := by
  constructor
  · intro a b ha hb
    rfl
  · intro h
    have hf : false = true := h () True.intro ()
    cases hf

/-! ## Identidades sintáctica, estructural y semántica -/

def UniqueInterpretation {A : Type u} (S : Component A) : Prop :=
  ∀ a b, S a → S b → a = b

def UniqueObservation {A : Type u} {B : Type v}
    (S : Component A) (observe : A → B) : Prop :=
  ∀ a b, S a → S b → observe a = observe b

theorem identity_implies_observational_identity {A : Type u} {B : Type v}
    {S : Component A} (h : UniqueInterpretation S) (observe : A → B) :
    UniqueObservation S observe := by
  intro a b ha hb
  exact congrArg observe (h a b ha hb)

theorem observational_identity_composes {A : Type u} {B : Type v} {C : Type w}
    {S : Component A} {f : A → B} (h : UniqueObservation S f) (g : B → C) :
    UniqueObservation S (fun a => g (f a)) := by
  intro a b ha hb
  exact congrArg g (h a b ha hb)

/-! ## Ejemplo finito: vecindades signadas de radio uno (estrellas)

Se conserva el tipo de centro por separado. Los conteos de signos clasifican
estrellas sin nombres ni orden de hojas, con grado total a lo sumo tres.
No se presupone que esta información local determine una propiedad global.
-/

inductive CenterKind where
  | clause
  | variable
  deriving DecidableEq, Repr

structure StarSignature where
  center : CenterKind
  positive : Nat
  negative : Nat
  deriving DecidableEq, Repr

def StarSignature.degree (s : StarSignature) : Nat := s.positive + s.negative

def boundedStar (s : StarSignature) : Prop := s.degree ≤ 3

def nonemptyStar (s : StarSignature) : Prop := 0 < s.degree ∧ boundedStar s

/-- Las nueve firmas no vacías para cada tipo de centro. -/
def starCounts : List (Nat × Nat) :=
  [(1,0), (0,1), (2,0), (1,1), (0,2), (3,0), (2,1), (1,2), (0,3)]

def starCatalog (k : CenterKind) : List StarSignature :=
  starCounts.map (fun p => ⟨k, p.1, p.2⟩)

theorem star_catalog_count (k : CenterKind) : (starCatalog k).length = 9 := rfl

/-!
## Estado de la investigación

Los teoremas anteriores expresan consecuencias del método abstracto.
Una especificación concreta, la existencia de un programa que la satisfaga,
la extracción efectiva de ese programa y sus garantías de complejidad son
problemas distintos. Este archivo no afirma que se hayan resuelto.
-/

end TautologicalMethod


/- Reconstrucción mediante restricciones semánticas.
   La equivalencia se expresa punto a punto para evitar principios de
   extensionalidad. Un componente más fino admite menos candidatos. -/
namespace Reconstruccion
universe u v
abbrev Componente (A : Type u) := A → Prop
variable {A : Type u} {B : Type v}

def total : Componente A := fun _ => True
def refina (X Y : Componente A) := ∀ x, X x → Y x
def equiv (X Y : Componente A) := ∀ x, X x ↔ Y x
def inter (X Y : Componente A) : Componente A := fun x => X x ∧ Y x
def existe (X : Componente A) := ∃ x, X x
def unico (X : Componente A) := ∃ x, X x ∧ ∀ z, X z → z = x

section
variable {X Y Z : Componente A}

theorem reflexiva : refina X X := fun _ h => h

theorem transitiva (h : refina X Y) (k : refina Y Z) : refina X Z :=
  fun x hx => k x (h x hx)

theorem equivalencia : equiv X Y ↔ refina X Y ∧ refina Y X :=
  ⟨fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩,
   fun h x => ⟨h.1 x, h.2 x⟩⟩

-- Propiedad universal de la intersección como ínfimo.
theorem infimo : refina Z (inter X Y) ↔ refina Z X ∧ refina Z Y :=
  ⟨fun h => ⟨fun z hz => (h z hz).1, fun z hz => (h z hz).2⟩,
   fun h z hz => ⟨h.1 z hz, h.2 z hz⟩⟩

theorem conmutativa : equiv (inter X Y) (inter Y X) :=
  fun _ => ⟨fun h => ⟨h.2,h.1⟩, fun h => ⟨h.2,h.1⟩⟩

theorem idempotente : equiv (inter X X) X :=
  fun _ => ⟨fun h => h.1, fun h => ⟨h,h⟩⟩
end

def conjunto (X : Componente A) (Y : Componente B) (R : A → B → Prop) :
    Componente (A × B) := fun p => X p.1 ∧ Y p.2 ∧ R p.1 p.2

def izq (J : Componente (A × B)) : Componente A := fun x => ∃ y, J (x,y)
def der (J : Componente (A × B)) : Componente B := fun y => ∃ x, J (x,y)

variable {X X' : Componente A} {Y Y' : Componente B} {R : A → B → Prop}
variable {J K : Componente (A × B)}

theorem monotonia (h : refina X X') (k : refina Y Y') :
    refina (conjunto X Y R) (conjunto X' Y' R) :=
  fun _ hp => ⟨h _ hp.1, k _ hp.2.1, hp.2.2⟩

theorem proyecciones_mono (h : refina J K) :
    refina (izq J) (izq K) ∧ refina (der J) (der K) := by
  constructor
  · intro x hx
    obtain ⟨y,hy⟩ := hx
    exact ⟨y,h _ hy⟩
  · intro y hy
    obtain ⟨x,hx⟩ := hy
    exact ⟨x,h _ hx⟩

theorem proyectar_refina :
    refina (izq (conjunto X Y R)) X ∧ refina (der (conjunto X Y R)) Y := by
  constructor
  · intro x hx
    obtain ⟨_,h⟩ := hx
    exact h.1
  · intro y hy
    obtain ⟨_,h⟩ := hy
    exact h.2.1

theorem conserva_izq :
    equiv (izq (conjunto X Y R)) X ↔ ∀ x, X x → ∃ y, Y y ∧ R x y := by
  constructor
  · intro h x hx
    obtain ⟨y,hy⟩ := (h x).mpr hx
    exact ⟨y,hy.2⟩
  · intro h x
    refine ⟨proyectar_refina.1 x, ?_⟩
    intro hx
    obtain ⟨y,hy⟩ := h x hx
    exact ⟨y,hx,hy⟩

-- Si se guarda la relación, se recupera exactamente el conjunto.
theorem con_relacion :
    let C := conjunto X Y R
    equiv (conjunto (izq C) (der C) R) C := by
  intro C p
  constructor
  · intro h
    exact ⟨proyectar_refina.1 _ h.1, proyectar_refina.2 _ h.2.1, h.2.2⟩
  · intro h
    exact ⟨⟨p.2,h⟩,⟨p.1,h⟩,h.2.2⟩

-- Sin la relación pueden aparecer combinaciones espurias.
def caja (C : Componente (A × B)) : Componente (A × B) :=
  fun p => izq C p.1 ∧ der C p.2

theorem inclusion : refina J (caja J) :=
  fun p h => ⟨⟨p.2,h⟩,⟨p.1,h⟩⟩

theorem exactitud : equiv (caja J) J ↔
    ∀ x y a b, J (x,y) → J (a,b) → J (x,b) := by
  constructor
  · intro h x y a b hxy hab
    exact (h (x,b)).mp ⟨⟨y,hxy⟩,⟨a,hab⟩⟩
  · intro h p
    refine ⟨?_, inclusion p⟩
    rintro ⟨⟨y,hy⟩,⟨a,ha⟩⟩
    exact h _ _ _ _ hy ha

theorem existencia : existe (conjunto X Y R) ↔ ∃ x, X x ∧ ∃ y, Y y ∧ R x y := by
  constructor
  · rintro ⟨p,h⟩
    exact ⟨p.1,h.1,p.2,h.2⟩
  · rintro ⟨x,hx,y,hy⟩
    exact ⟨(x,y),hx,hy⟩

-- Recuperación de un par a partir de su primera coordenada.
def funcional (C : Componente (A × B)) :=
  ∀ x y z, C (x,y) → C (x,z) → y = z

theorem recuperacion : funcional J ↔
    ∀ x, izq J x → unico (fun y => J (x,y)) := by
  constructor
  · rintro h x ⟨y,hy⟩
    exact ⟨y,hy,fun z hz => h x z y hz hy⟩
  · intro h x y z hy hz
    obtain ⟨_,_,k⟩ := h x ⟨y,hy⟩
    exact (k y hy).trans (k z hz).symm

theorem unicidad : unico J ↔ unico (izq J) ∧ funcional J := by
  constructor
  · rintro ⟨⟨x,y⟩,h,k⟩
    constructor
    · refine ⟨x,⟨y,h⟩,?_⟩
      rintro a ⟨b,hb⟩
      exact congrArg Prod.fst (k (a,b) hb)
    · intro a b c hb hc
      exact congrArg Prod.snd ((k (a,b) hb).trans (k (a,c) hc).symm)
  · rintro ⟨⟨x,⟨y,hy⟩,k⟩,f⟩
    refine ⟨(x,y),hy,?_⟩
    rintro ⟨a,b⟩ hab
    have e := k a ⟨b,hab⟩
    subst a
    exact congrArg (fun z => (x,z)) (f x b y hab hy)

/- Cada nodo puede relacionar interpretaciones compuestas de tipos distintos.
   El índice conserva la estructura de las tuplas. -/
inductive Plan : Type u → Type (u+1) where
  | hoja {T : Type u} (P : Componente T) : Plan T
  | nodo {S T : Type u} (i : Plan S) (d : Plan T) (r : S → T → Prop) :
      Plan (S × T)

def evaluar : {T : Type u} → Plan T → Componente T
  | _, .hoja P => P
  | _, .nodo i d r => conjunto (evaluar i) (evaluar d) r

def hojas : {T : Type u} → Plan T → Componente T
  | _, .hoja P => P
  | _, .nodo i d _ => fun p => hojas i p.1 ∧ hojas d p.2

def enlaces : {T : Type u} → Plan T → Componente T
  | _, .hoja _ => total
  | _, .nodo i d r => fun p => enlaces i p.1 ∧ enlaces d p.2 ∧ r p.1 p.2

-- Corrección y completitud para cualquier profundidad finita.
theorem composicion (t : Plan A) :
    equiv (evaluar t) (inter (hojas t) (enlaces t)) := by
  induction t with
  | hoja P => exact fun _ => ⟨fun h => ⟨h,trivial⟩, fun h => h.1⟩
  | nodo i d r hi hd =>
    intro p
    constructor
    · intro h
      have a := (hi p.1).mp h.1
      have b := (hd p.2).mp h.2.1
      exact ⟨⟨a.1,b.1⟩,a.2,b.2,h.2.2⟩
    · intro h
      exact ⟨(hi _).mpr ⟨h.1.1,h.2.1⟩,
             (hd _).mpr ⟨h.1.2,h.2.2.1⟩,h.2.2.2⟩

namespace Ejemplos

def diagonal : Componente (Bool × Bool) := conjunto total total Eq
def opuestos : Componente (Bool × Bool) := conjunto total total (fun x y => x ≠ y)

theorem misma_imagen :
    equiv (izq diagonal) (izq opuestos) ∧
    equiv (der diagonal) (der opuestos) ∧ ¬ equiv diagonal opuestos := by
  refine ⟨?_,?_,?_⟩
  · intro x
    exact ⟨fun _ => ⟨!x,trivial,trivial,by cases x <;> decide⟩,
           fun _ => ⟨x,trivial,trivial,rfl⟩⟩
  · intro y
    exact ⟨fun _ => ⟨!y,trivial,trivial,by cases y <;> decide⟩,
           fun _ => ⟨y,trivial,trivial,rfl⟩⟩
  · intro h
    exact ((h (true,true)).mp ⟨trivial,trivial,rfl⟩).2.2 rfl

theorem par_espurio : caja diagonal (true,false) ∧ ¬ diagonal (true,false) :=
  ⟨⟨⟨true,trivial,trivial,rfl⟩,⟨false,trivial,trivial,rfl⟩⟩,
   fun h => Bool.noConfusion h.2.2⟩

-- Cada entrada determina la salida, pero hay dos pares posibles.
theorem local_sin_global : funcional diagonal ∧ ¬ unico diagonal := by
  refine ⟨fun _ _ _ h k => h.2.2.symm.trans k.2.2, ?_⟩
  rintro ⟨_,_,k⟩
  have e := (k (true,true) ⟨trivial,trivial,rfl⟩).trans
    (k (false,false) ⟨trivial,trivial,rfl⟩).symm
  exact Bool.noConfusion (congrArg Prod.fst e)

theorem incompatibles :
    ¬ existe (conjunto (fun x => x = true) (fun y => y = false) Eq) := by
  rintro ⟨_,a,b,c⟩
  exact Bool.noConfusion (a.symm.trans (c.trans b))

def cadena : Plan ((Nat × Nat) × Nat) :=
  .nodo (.nodo (.hoja (fun x => x = 2)) (.hoja total)
    (fun x y => y = x + 1)) (.hoja total) (fun p z => z = p.1 + p.2)

theorem cadena_unica : unico (evaluar cadena) := by
  refine ⟨((2,3),5),⟨⟨rfl,trivial,rfl⟩,trivial,rfl⟩,?_⟩
  rintro ⟨⟨x,y⟩,z⟩ h
  change (x = 2 ∧ True ∧ y = x + 1) ∧ True ∧ z = x + y at h
  obtain ⟨⟨rfl,_,rfl⟩,_,rfl⟩ := h
  rfl

end Ejemplos
end Reconstruccion


namespace Redes
/- 1–2. Grafos simples no dirigidos. none indica ausencia de arista.
   La última hipótesis da puertos con relleno (el propio vértice).
   Se deduce la cota de dos salidas tras entrar por una arista.
   No se supone finitud del grafo ni ausencia de ciclos. -/
structure Red (V : Type) where
  lado : V → Bool
  signo : V → V → Option Bool
  sim : ∀ x y, signo x y = signo y x
  bip : ∀ x y, signo x y ≠ none → lado x ≠ lado y
  tres : ∀ x, ∃ a b c, ∀ y, signo x y ≠ none → y = a ∨ y = b ∨ y = c
variable {V W : Type} (G : Red V)
def inc (x y : V) := G.signo x y ≠ none

theorem dos (p x : V) (e : inc G p x) :
    ∃ a b, ∀ y, inc G x y → y ≠ p → y = a ∨ y = b := by
  obtain ⟨a,b,c,k⟩ := G.tres x
  have h : inc G x p := by unfold inc; rw [G.sim]; exact e
  rcases k p h with rfl | rfl | rfl
  · exact ⟨b,c,fun y f d => (k y f).resolve_left d⟩
  · refine ⟨a,c,?_⟩
    intro y f d
    rcases k y f with u | u | u
    · exact .inl u
    · exact (d u).elim
    · exact .inr u
  · refine ⟨a,b,?_⟩
    intro y f d
    rcases k y f with u | u | u
    · exact .inl u
    · exact .inr u
    · exact (d u).elim

theorem sin_lazos (x : V) : ¬ inc G x x := fun h => G.bip x x h rfl

def bola : Nat → V → V → Prop
  | 0, x, z => z = x
  | n+1, x, z => z = x ∨ ∃ y, inc G x y ∧ bola n y z

-- Una cobertura de tamaño k implica cardinalidad ≤ k incluso con repeticiones.
def cubre (P : V → Prop) (k : Nat) :=
  ∃ l : List V, l.length = k ∧ ∀ z, P z → z ∈ l

-- Rama sin retorno inmediato. Los puertos libres se rellenan con la raíz.
def rama : Nat → V → V → V → Prop
  | 0, _, x, z => z = x
  | n+1, p, x, z => z = x ∨ ∃ y, inc G x y ∧ y ≠ p ∧ rama n x y z

theorem extender (n : Nat) (p x z : V) :
    rama G n p x z → rama G (n+1) p x z := by
  induction n generalizing p x with
  | zero => exact fun h => Or.inl h
  | succ n ih =>
    rintro (h | ⟨y,e,d,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y,e,d,ih x y h⟩

theorem crece (n : Nat) (x z : V) : bola G n x z → bola G (n+1) x z := by
  induction n generalizing x with
  | zero => exact fun h => Or.inl h
  | succ n ih =>
    rintro (h | ⟨y,e,h⟩)
    · exact Or.inl h
    · exact Or.inr ⟨y,e,ih y h⟩

-- Un paseo que vuelve al padre puede acortarse en dos pasos.
theorem recorte (n : Nat) (p x z : V) (h : bola G (n+1) x z) :
    rama G (n+1) p x z ∨ bola G n p z := by
  induction n generalizing p x with
  | zero =>
    rcases h with h | ⟨y,e,h⟩
    · exact Or.inl (Or.inl h)
    by_cases d : y = p
    · exact Or.inr (d ▸ h : bola G _ p z)
    exact Or.inl (Or.inr ⟨y,e,d,h⟩)
  | succ n ih =>
    rcases h with h | ⟨y,e,h⟩
    · exact Or.inl (Or.inl h)
    by_cases d : y = p
    · exact Or.inr (d ▸ h : bola G _ p z)
    rcases ih x y h with k | k
    · exact Or.inl (Or.inr ⟨y,e,d,k⟩)
    rcases ih p x (crece G n x z k) with a | a
    · exact Or.inl (extender G _ _ _ _ a)
    · exact Or.inr (crece G n p z a)

theorem reducir (n : Nat) (x z : V) : bola G n x z → rama G n x x z := by
  induction n with
  | zero => exact fun h => h
  | succ n ih =>
    intro h
    rcases recorte G n x x z h with a | a
    · exact a
    · exact extender G n x x z (ih a)

def cap : Nat → Nat
  | 0 => 1
  | n+1 => 1 + cap n + cap n

theorem potencia (n : Nat) : cap n + 1 = 2^(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [cap, Nat.pow_succ _ (n+1), ← ih]; omega

theorem cubrir_rama (n : Nat) (p x : V) :
    cubre (fun z => inc G p x ∧ rama G n p x z) (cap n) := by
  induction n generalizing p x with
  | zero => exact ⟨[x],rfl,fun z h => List.mem_singleton.mpr h.2⟩
  | succ n ih =>
    by_cases e : inc G p x
    · obtain ⟨a,b,k⟩ := dos G p x e
      obtain ⟨l,hl,fl⟩ := ih x a
      obtain ⟨m,hm,fm⟩ := ih x b
      refine ⟨x :: (l ++ m), by rw [List.length_cons,List.length_append,hl,hm,cap]; omega,?_⟩
      rintro z ⟨_,h | ⟨y,f,d,h⟩⟩
      · exact List.mem_cons.mpr (.inl h)
      apply List.mem_cons.mpr
      right
      apply List.mem_append.mpr
      rcases k y f d with rfl | rfl
      · exact .inl (fl z ⟨f,h⟩)
      · exact .inr (fm z ⟨f,h⟩)
    · exact ⟨List.replicate (cap (n+1)) x,List.length_replicate _ _,fun _ h => (e h.1).elim⟩

theorem cota (r : Nat) (x : V) : cubre (bola G r x) (3 * 2^r - 2) := by
  cases r with
  | zero => exact ⟨[x],rfl,fun _ h => List.mem_singleton.mpr h⟩
  | succ n =>
    obtain ⟨a,b,c,k⟩ := G.tres x
    obtain ⟨l,hl,fl⟩ := cubrir_rama G n x a
    obtain ⟨m,hm,fm⟩ := cubrir_rama G n x b
    obtain ⟨t,ht,ft⟩ := cubrir_rama G n x c
    refine ⟨x :: (l ++ (m ++ t)),?_,?_⟩
    · rw [List.length_cons,List.length_append,List.length_append,hl,hm,ht,← potencia]
      omega
    intro z hz
    apply List.mem_cons.mpr
    rcases reducir G _ _ _ hz with h | ⟨y,e,_,h⟩
    · exact .inl h
    right
    rw [List.mem_append,List.mem_append]
    rcases k y e with rfl | rfl | rfl
    · exact .inl (fl z ⟨e,h⟩)
    · exact .inr (.inl (fm z ⟨e,h⟩))
    · exact .inr (.inr (ft z ⟨e,h⟩))

theorem longitud (l m : List V) (nd : l.Nodup) (sub : ∀ a, a ∈ l → a ∈ m) :
    l.length ≤ m.length := by
  letI : DecidableEq V := Classical.typeDecidableEq V
  induction l generalizing m with
  | nil => exact Nat.zero_le _
  | cons a l ih =>
    obtain ⟨fuera,resto⟩ := List.nodup_cons.mp nd
    have h := sub a (List.mem_cons.mpr (.inl rfl))
    have k : l.length ≤ (m.erase a).length := by
      apply ih _ resto
      intro b hb
      have d : b ≠ a := by intro e; subst b; exact fuera hb
      exact (List.mem_erase_of_ne d).mpr (sub b (List.mem_cons.mpr (.inr hb)))
    rw [List.length_erase_of_mem h] at k
    have pos : m ≠ [] := by intro e; subst m; contradiction
    have := List.length_pos.mpr pos
    rw [List.length_cons]
    omega

theorem vertices (r : Nat) (x : V) (l : List V) (nd : l.Nodup)
    (dentro : ∀ a, a ∈ l → bola G r x a) : l.length ≤ 3 * 2^r - 2 := by
  obtain ⟨m,h,k⟩ := cota G r x
  rw [← h]
  exact longitud l m nd (fun a ha => k a (dentro a ha))

/- Isomorfismo relacional entre las bolas inducidas. La equivalencia de
   igualdades garantiza funcionalidad e inyectividad en ambas direcciones. -/
structure Iso (H : Red W) (r : Nat) (x : V) (y : W) (F : V → W → Prop) : Prop where
  raiz : F x y
  ida : ∀ a, bola G r x a → ∃ b, F a b
  vuelta : ∀ b, bola H r y b → ∃ a, F a b
  dentro : ∀ a b, F a b → bola G r x a ∧ bola H r y b
  igual : ∀ a b c d, F a b → F c d → (a = c ↔ b = d)
  color : ∀ a b, F a b → G.lado a = H.lado b
  arco : ∀ a b c d, F a b → F c d → G.signo a c = H.signo b d

-- Tabla finita de posiciones. Se permiten posiciones repetidas o inactivas.
structure Tabla (n : Nat) where
  activa : Fin n → Prop
  centro : Fin n → Prop
  misma : Fin n → Fin n → Prop
  lado : Fin n → Bool
  signo : Fin n → Fin n → Option Bool

structure Realiza (r : Nat) (x : V) {n : Nat} (T : Tabla n)
    (E : Fin n → V → Prop) : Prop where
  cub : ∀ a, bola G r x a → ∃ i, E i a
  rango : ∀ i a, E i a → bola G r x a
  act : ∀ i, T.activa i ↔ ∃ a, E i a
  cen : ∀ i a, E i a → (T.centro i ↔ a = x)
  eqv : ∀ i j a b, E i a → E j b → (T.misma i j ↔ a = b)
  col : ∀ i a, E i a → T.lado i = G.lado a
  sig : ∀ i j a b, E i a → E j b → T.signo i j = G.signo a b

theorem tabla (r : Nat) (x : V) :
    ∃ (T : Tabla (3*2^r-2)), ∃ E, Realiza G r x T E := by
  obtain ⟨l,h,k⟩ := cota G r x
  generalize 3*2^r-2 = n at *
  subst n
  refine ⟨⟨fun i => bola G r x (l.get i),fun i => l.get i = x,
    fun i j => l.get i = l.get j,fun i => G.lado (l.get i),
    fun i j => G.signo (l.get i) (l.get j)⟩,
    fun i a => bola G r x a ∧ l.get i = a,?_⟩
  constructor
  · intro a ha
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (k a ha)
    exact ⟨i,ha,hi⟩
  · exact fun _ _ h => h.1
  · exact fun i => ⟨fun h => ⟨_,h,rfl⟩,by rintro ⟨a,h,rfl⟩; exact h⟩
  · rintro i a ⟨_,rfl⟩; exact Iff.rfl
  · rintro i j a b ⟨_,rfl⟩ ⟨_,rfl⟩; exact Iff.rfl
  · exact fun _ _ h => congrArg G.lado h.2
  · rintro i j a b ⟨_,rfl⟩ ⟨_,rfl⟩; rfl

theorem clasificacion (H : Red W) (r : Nat) (x : V) (y : W) :
    (∃ F, Iso G H r x y F) ↔
    ∃ (T : Tabla (3*2^r-2)), ∃ E D, Realiza G r x T E ∧ Realiza H r y T D := by
  constructor
  · rintro ⟨F,f⟩
    obtain ⟨T,E,e⟩ := tabla G r x
    refine ⟨T,E,fun i b => ∃ a, E i a ∧ F a b,e,?_⟩
    constructor
    · intro b hb
      obtain ⟨a,p⟩ := f.vuelta b hb
      obtain ⟨i,q⟩ := e.cub a (f.dentro _ _ p).1
      exact ⟨i,a,q,p⟩
    · rintro i b ⟨a,_,p⟩; exact (f.dentro _ _ p).2
    · intro i
      rw [e.act]
      constructor
      · rintro ⟨a,q⟩
        obtain ⟨b,p⟩ := f.ida a (e.rango _ _ q)
        exact ⟨b,a,q,p⟩
      · rintro ⟨b,a,q,_⟩; exact ⟨a,q⟩
    · rintro i b ⟨a,q,p⟩
      exact (e.cen _ _ q).trans (f.igual _ _ _ _ p f.raiz)
    · rintro i j b d ⟨a,q,p⟩ ⟨c,s,t⟩
      exact (e.eqv _ _ _ _ q s).trans (f.igual _ _ _ _ p t)
    · rintro i b ⟨a,q,p⟩; exact (e.col _ _ q).trans (f.color _ _ p)
    · rintro i j b d ⟨a,q,p⟩ ⟨c,s,t⟩
      exact (e.sig _ _ _ _ q s).trans (f.arco _ _ _ _ p t)
  · rintro ⟨T,E,D,e,d⟩
    refine ⟨fun a b => ∃ i, E i a ∧ D i b,?_⟩
    constructor
    · have h : bola G r x x := by cases r with
        | zero => rfl
        | succ => exact .inl rfl
      obtain ⟨i,q⟩ := e.cub x h
      obtain ⟨b,p⟩ := (d.act i).mp ((e.act i).mpr ⟨x,q⟩)
      have hb := (d.cen _ _ p).mp ((e.cen _ _ q).mpr rfl)
      exact ⟨i,q,hb ▸ p⟩
    · intro a ha
      obtain ⟨i,q⟩ := e.cub a ha
      obtain ⟨b,p⟩ := (d.act i).mp ((e.act i).mpr ⟨a,q⟩)
      exact ⟨b,i,q,p⟩
    · intro b hb
      obtain ⟨i,p⟩ := d.cub b hb
      obtain ⟨a,q⟩ := (e.act i).mp ((d.act i).mpr ⟨b,p⟩)
      exact ⟨a,i,q,p⟩
    · rintro a b ⟨i,q,p⟩; exact ⟨e.rango _ _ q,d.rango _ _ p⟩
    · rintro a b c u ⟨i,q,p⟩ ⟨j,s,t⟩
      exact (e.eqv _ _ _ _ q s).symm.trans (d.eqv _ _ _ _ p t)
    · rintro a b ⟨i,q,p⟩; exact (e.col _ _ q).symm.trans (d.col _ _ p)
    · rintro a b c u ⟨i,q,p⟩ ⟨j,s,t⟩
      exact (e.sig _ _ _ _ q s).symm.trans (d.sig _ _ _ _ p t)

def par (s : Bool) : Red Bool where
  lado := id
  signo a b := if a = b then none else some s
  sim := by intro a b; cases a <;> cases b <;> rfl
  bip := by intro a b h k; change a = b at k; subst b; exact h (if_pos rfl)
  tres := by intro x; exact ⟨true,false,x,by intro y _; cases y <;> simp⟩

theorem signo_importa : ¬ ∃ F, Iso (par true) (par false) 1 false false F := by
  rintro ⟨F,f⟩
  obtain ⟨b,h⟩ := f.ida true (.inr ⟨true,by intro h; contradiction,rfl⟩)
  have k := f.arco _ _ _ _ f.raiz h
  cases b <;> contradiction
end Redes

namespace Sistemas
open Reconstruccion
variable {A B V : Type}

/- 3–5. Una instancia asigna un esquema a cada nodo. El esquema admite
   un par entrada/salida y los enlaces conectan salidas con entradas.
   Solo el catálogo de esquemas debe ser finito. -/
structure Gramatica (A : Type) where
  numero : Nat
  regla : Fin numero → A → A → Prop
  entrada : Fin numero → Componente A
  salida : Fin numero → Componente A

def produccion (g : Gramatica A) (i : Fin g.numero) :=
  conjunto (g.entrada i) (g.salida i) (g.regla i)

theorem maximal (g : Gramatica A) (i : Fin g.numero) (P : Componente (A × A)) :
    refina P (produccion g i) ↔
    ∀ x y, P (x,y) → g.entrada i x ∧ g.salida i y ∧ g.regla i x y :=
  ⟨fun h x y => h (x,y),fun h p => h p.1 p.2⟩

structure Instancia (V A : Type) where
  g : Gramatica A
  tipo : V → Fin g.numero
  dep : V → V → Prop
  enlace : V → V → A → A → Prop
  ley : (V → A × A) → Prop

def locales (S : Instancia V A) (f : V → A × A) :=
  (∀ v, produccion S.g (S.tipo v) (f v)) ∧
  ∀ v w, S.dep v w → S.enlace v w (f v).2 (f w).1

def modelos (S : Instancia V A) := inter (locales S) S.ley

theorem global_local (S : Instancia V A) : refina (modelos S) (locales S) :=
  fun _ h => h.1

def copia : Gramatica Bool :=
  ⟨1,fun _ => Eq,fun _ => total,fun _ => total⟩

def conflicto : Instancia Bool Bool :=
  ⟨copia,fun _ => ⟨0,by decide⟩,fun x y => x = false ∧ y = true,
    fun _ _ => Eq,fun f => (f false).1 ≠ (f true).2⟩

theorem local_insuficiente : existe (locales conflicto) ∧ ¬ existe (modelos conflicto) := by
  refine ⟨⟨fun _ => (true,true),fun _ => ⟨trivial,trivial,rfl⟩,fun _ _ _ => rfl⟩,?_⟩
  rintro ⟨f,⟨h,k⟩,d⟩
  have e : (f false).2 = (f true).1 := k false true ⟨rfl,rfl⟩
  exact d (((h false).2.2.trans e).trans (h true).2.2)

/- 6. Caminos de longitud positiva. El cierre reflexivo es un orden
   parcial bajo aciclicidad. Una ordenación asigna posiciones distintas. -/
inductive Camino (E : V → V → Prop) : V → V → Prop where
  | paso {x y} : E x y → Camino E x y
  | mas {x y z} : Camino E x y → E y z → Camino E x z

variable {E : V → V → Prop} {x y z : V}
def aciclico (D : V → V → Prop) := ∀ a, ¬ Camino D a a
def antes (D : V → V → Prop) (a b : V) := a = b ∨ Camino D a b

structure Parcial (R : V → V → Prop) : Prop where
  refl : ∀ a, R a a
  trans : ∀ a b c, R a b → R b c → R a c
  anti : ∀ a b, R a b → R b a → a = b

theorem concatenar (h : Camino E x y) (k : Camino E y z) : Camino E x z := by
  induction k with
  | paso e => exact .mas h e
  | mas _ e ih => exact .mas ih e

theorem orden (h : aciclico E) : Parcial (antes E) := by
  constructor
  · exact fun _ => .inl rfl
  · rintro a b c (rfl | p) q
    · exact q
    rcases q with rfl | q
    · exact .inr p
    exact .inr (concatenar p q)
  · rintro a b (e | p) (f | q)
    · exact e
    · exact e
    · exact f.symm
    · exact (h a (concatenar p q)).elim

def topo (D : V → V → Prop) (t : V → Nat) :=
  (∀ a b, t a = t b → a = b) ∧ ∀ a b, D a b → t a < t b

theorem ascenso {t : V → Nat} (h : topo E t) (p : Camino E x y) : t x < t y := by
  induction p with
  | paso e => exact h.2 _ _ e
  | mas _ e ih => exact Nat.lt_trans ih (h.2 _ _ e)

theorem sin_ciclos {t : V → Nat} (h : topo E t) : aciclico E :=
  fun _ p => Nat.lt_irrefl _ (ascenso h p)

def cuenta (p : V → Bool) : List V → Nat
  | [] => 0
  | a::l => (if p a then 1 else 0) + cuenta p l

theorem cuenta_mono (p q : V → Bool) (h : ∀ a, p a = true → q a = true)
    (l : List V) : cuenta p l ≤ cuenta q l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    rw [cuenta,cuenta]
    apply Nat.add_le_add _ ih
    by_cases k : p a = true
    · rw [if_pos k,if_pos (h a k)]; exact Nat.le_refl _
    · rw [if_neg k]; exact Nat.zero_le _

theorem cuenta_lt (p q : V → Bool) (h : ∀ a, p a = true → q a = true)
    (l : List V) (m : x ∈ l) (d : p x ≠ true) (s : q x = true) :
    cuenta p l < cuenta q l := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [cuenta,cuenta]
    rcases List.mem_cons.mp m with rfl | m
    · rw [if_neg d,if_pos s]
      have := cuenta_mono p q h l
      omega
    · have k := ih m
      by_cases u : p a = true
      · rw [if_pos u,if_pos (h a u)]; omega
      · rw [if_neg u]; omega

-- Se cuentan predecesores y se desempata usando el índice finito.
theorem topologica {n : Nat} {D : Fin n → Fin n → Prop}
    (l : List (Fin n)) (todo : ∀ i, i ∈ l)
    (test : Fin n → Fin n → Bool)
    (correcto : ∀ a b, test a b = true ↔ Camino D a b) :
    aciclico D ↔ ∃ t, topo D t := by
  refine ⟨?_,by rintro ⟨t,h⟩; exact sin_ciclos h⟩
  intro h
  let c := fun b => cuenta (fun a => test a b) l
  have salto : ∀ a b : Fin n, c a < c b → c a * n + a.val < c b * n + b.val := by
    intro a b k
    have u := Nat.mul_le_mul_right n k
    rw [Nat.succ_mul] at u
    omega
  refine ⟨fun a => c a * n + a.val,?_,?_⟩
  · intro a b e
    change c a * n + a.val = c b * n + b.val at e
    rcases Nat.lt_trichotomy (c a) (c b) with k | k | k
    · exact (Nat.ne_of_lt (salto a b k) e).elim
    · rw [k] at e; exact Fin.ext (Nat.add_left_cancel e)
    · exact (Nat.ne_of_lt (salto b a k) e.symm).elim
  · intro a b e
    apply salto
    exact cuenta_lt (fun i => test i a) (fun i => test i b)
      (fun i p => (correcto i b).mpr (.mas ((correcto i a).mp p) e))
      l (todo a) (fun p => h a ((correcto a a).mp p)) ((correcto a b).mpr (.paso e))

theorem bucle : Parcial (antes (fun _ _ : Unit => True)) ∧
    ¬ aciclico (fun _ _ : Unit => True) :=
  ⟨⟨fun _ => .inl rfl,fun _ _ _ _ _ => .inr (.paso trivial),
    by intro a b _ _; cases a; cases b; rfl⟩,fun h => h () (.paso trivial)⟩

/- 7–8. Árboles de inferencias binarias y reiteraciones de una conclusión.
   La solidez de cada regla es una hipótesis semántica independiente. -/
inductive Prueba (A : Type) where
  | base (a : A)
  | reiterar (p : Prueba A)
  | unir (a : A) (p q : Prueba A)

namespace Prueba
def fin : Prueba A → A
  | .base a => a
  | .reiterar p => fin p
  | .unir a _ _ => a

def valida (H : A → Prop) (R : A → A → A → Prop) : Prueba A → Prop
  | .base a => H a
  | .reiterar p => valida H R p
  | .unir a p q => valida H R p ∧ valida H R q ∧ R p.fin q.fin a

def limpiar : Prueba A → Prueba A
  | .base a => .base a
  | .reiterar p => limpiar p
  | .unir a p q => .unir a (limpiar p) (limpiar q)

def tam : Prueba A → Nat
  | .base _ => 1
  | .reiterar p => tam p + 1
  | .unir _ p q => tam p + tam q + 1

def rep : Prueba A → Nat
  | .base _ => 0
  | .reiterar p => rep p + 1
  | .unir _ p q => rep p + rep q

theorem conclusion (p : Prueba A) : p.limpiar.fin = p.fin := by
  induction p with
  | base => rfl
  | reiterar _ ih => exact ih
  | unir => rfl

theorem preserva (H : A → Prop) (R : A → A → A → Prop) (p : Prueba A) :
    valida H R p.limpiar ↔ valida H R p := by
  induction p with
  | base => exact Iff.rfl
  | reiterar _ ih => exact ih
  | unir a p q i j => rw [limpiar,valida,valida,i,j,conclusion,conclusion]

theorem semantica {H S : A → Prop} {R : A → A → A → Prop}
    (baseSolida : ∀ a, H a → S a)
    (reglaSolida : ∀ a b c, S a → S b → R a b c → S c)
    (p : Prueba A) (h : valida H R p) : S p.limpiar.fin := by
  rw [conclusion]
  induction p with
  | base a => exact baseSolida a h
  | reiterar _ ih => exact ih h
  | unir a p q i j => exact reglaSolida _ _ _ (i h.1) (j h.2.1) h.2.2

theorem balance (p : Prueba A) : p.limpiar.tam + p.rep = p.tam := by
  induction p with
  | base => rfl
  | reiterar p ih => rw [limpiar,rep,tam]; omega
  | unir a p q i j => rw [limpiar,tam,tam,rep]; omega

theorem reduccion (p : Prueba A) : p.limpiar.tam < p.tam ↔ 0 < p.rep := by
  have := balance p
  omega

theorem crecer (H : A → Prop) (R : A → A → A → Prop) (p : Prueba A) :
    (valida H R p.reiterar ↔ valida H R p) ∧ p.reiterar.fin = p.fin ∧
    p.tam < p.reiterar.tam := ⟨Iff.rfl,rfl,Nat.lt_succ_self _⟩

theorem ejemplo : (reiterar (base true)).limpiar.tam = 1 ∧
    (reiterar (base true)).tam = 2 := ⟨rfl,rfl⟩
end Prueba

/- 9–10. Representar un conjunto exige un código de predicado.
   Construir un objeto exige un programa permitido que entregue un testigo.
   Constructor vive en Type y contiene datos. La mera posibilidad vive en Prop. -/
def representable {C : Type} (leer : C → A → Prop) (P : Componente A) :=
  ∃ c, equiv (leer c) P

structure Constructor {C : Type} (ejecutar : C → A) (P : Componente A) where
  codigo : C
  correcto : P (ejecutar codigo)

def construible {C : Type} (ejecutar : C → A) (P : Componente A) :=
  Nonempty (Constructor ejecutar P)

theorem construir_existe {C : Type} {f : C → A} {P : Componente A}
    (h : construible f P) : existe P := by
  obtain ⟨c⟩ := h
  exact ⟨f c.codigo,c.correcto⟩

theorem completo {C : Type} (f : C → A) (h : ∀ a, ∃ c, f c = a)
    (P : Componente A) : construible f P ↔ existe P := by
  refine ⟨construir_existe,?_⟩
  rintro ⟨a,ha⟩
  obtain ⟨c,rfl⟩ := h a
  exact ⟨⟨c,ha⟩⟩

theorem solo_falso :
    unico (fun b : Bool => b = true) ∧
    ¬ construible (fun _ : Unit => false) (fun b => b = true) ∧
    ¬ representable (fun _ : Unit => (total : Componente Bool)) (fun b => b = true) := by
  refine ⟨⟨true,rfl,fun _ h => h⟩,?_,?_⟩
  · rintro ⟨c⟩; exact Bool.noConfusion c.correcto
  · rintro ⟨_,h⟩; exact Bool.noConfusion ((h false).mp trivial)

theorem codigo_vacio :
    representable (fun _ : Unit => fun _ : Bool => False) (fun _ => False) ∧
    ¬ existe (fun _ : Bool => False) :=
  ⟨⟨(),fun _ => Iff.rfl⟩,by rintro ⟨_,h⟩; exact h⟩

theorem varios : construible id (total : Componente Bool) ∧
    ¬ unico (total : Componente Bool) := by
  refine ⟨⟨⟨true,trivial⟩⟩,?_⟩
  rintro ⟨_,_,h⟩
  exact Bool.noConfusion ((h true trivial).trans (h false trivial).symm)

theorem no_vacio (P Q : Componente A) :
    existe (inter P Q) ↔ ∃ a, P a ∧ Q a := Iff.rfl

theorem refinar_unico {P Q : Componente A} {a : A}
    (ha : P a) (hu : ∀ b, P b → b = a) :
    existe (inter P Q) ↔ Q a := by
  constructor
  · rintro ⟨b,p,q⟩; exact hu b p ▸ q
  · exact fun q => ⟨a,ha,q⟩

theorem disjuntos :
    existe (fun b => b = true) ∧ existe (fun b => b = false) ∧
    ¬ existe (inter (fun b => b = true) (fun b => b = false)) := by
  refine ⟨⟨true,rfl⟩,⟨false,rfl⟩,?_⟩
  rintro ⟨b,p,q⟩
  exact Bool.noConfusion (p.symm.trans q)

/- 11. La composición existencial olvida los estados intermedios. -/
def comp {C : Type} (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) :=
  ∃ b, R a b ∧ S b c

theorem asociativa {C D : Type} (R : A → B → Prop) (S : B → C → Prop)
    (T : C → D → Prop) (a : A) (d : D) :
    comp (comp R S) T a d ↔ comp R (comp S T) a d := by
  constructor
  · rintro ⟨c,⟨b,h,k⟩,t⟩; exact ⟨b,h,c,k,t⟩
  · rintro ⟨b,h,c,k,t⟩; exact ⟨c,⟨b,h,k⟩,t⟩

def cadena : List (A → A → Prop) → A → A → Prop
  | [] => Eq
  | r::rs => comp r (cadena rs)

theorem separar (l m : List (A → A → Prop)) (a b : A) :
    cadena (l ++ m) a b ↔ comp (cadena l) (cadena m) a b := by
  induction l generalizing a with
  | nil =>
    constructor
    · exact fun h => ⟨a,rfl,h⟩
    · rintro ⟨c,e,h⟩; change a = c at e; subst c; exact h
  | cons r l ih =>
    change comp r (cadena (l ++ m)) a b ↔ comp (comp r (cadena l)) (cadena m) a b
    rw [asociativa]
    constructor
    · rintro ⟨c,h,k⟩; exact ⟨c,h,(ih c).mp k⟩
    · rintro ⟨c,h,k⟩; exact ⟨c,h,(ih c).mpr k⟩

theorem intermedio_unico (R S : A → A → Prop) (a b : A)
    (h : comp R S a b) (f : ∀ x y, R a x → R a y → x = y) :
    unico (fun x => R a x ∧ S x b) := by
  obtain ⟨x,p,q⟩ := h
  exact ⟨x,⟨p,q⟩,fun y k => f y x k.1 p⟩

theorem perdida : comp (fun _ _ : Bool => True) (fun _ _ : Bool => True) true false ∧
    ¬ unico (fun _ : Bool => True ∧ True) := by
  refine ⟨⟨false,trivial,trivial⟩,?_⟩
  rintro ⟨_,_,h⟩
  exact Bool.noConfusion ((h true ⟨trivial,trivial⟩).trans (h false ⟨trivial,trivial⟩).symm)

/- 12. Se distingue un verificador de certificados de un decisor total.
   La búsqueda devuelve la respuesta y el número de llamadas al verificador.
   El coste interno de cada llamada queda fuera de esta medida. -/
def certificado (v : A → B → Bool) (a : A) := ∃ b, v a b = true
def decideBien (P : A → Prop) (d : A → Bool) := ∀ a, d a = true ↔ P a

def buscar (v : B → Bool) : List B → Bool × Nat
  | [] => (false,0)
  | b::l => if v b then (true,1) else
      let t := buscar v l
      (t.1,t.2 + 1)

theorem busqueda (v : B → Bool) (l : List B) :
    (buscar v l).1 = true ↔ ∃ b, b ∈ l ∧ v b = true := by
  induction l with
  | nil =>
    constructor
    · intro h; contradiction
    · rintro ⟨_,h,_⟩; contradiction
  | cons b l ih =>
    rw [buscar]
    by_cases e : v b = true
    · rw [if_pos e]
      exact ⟨fun _ => ⟨b,List.mem_cons.mpr (.inl rfl),e⟩,fun _ => rfl⟩
    · rw [if_neg e]
      constructor
      · intro h
        obtain ⟨c,m,k⟩ := ih.mp h
        exact ⟨c,List.mem_cons.mpr (.inr m),k⟩
      · rintro ⟨c,m,k⟩
        rcases List.mem_cons.mp m with rfl | m
        · exact (e k).elim
        exact ih.mpr ⟨c,m,k⟩

theorem coste (v : B → Bool) (l : List B) : (buscar v l).2 ≤ l.length := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons b l ih =>
    rw [buscar,List.length_cons]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ ih

theorem enumeracion (v : A → B → Bool) (candidatos : A → List B)
    (cobertura : ∀ a, certificado v a → ∃ b, b ∈ candidatos a ∧ v a b = true) :
    decideBien (certificado v) (fun a => (buscar (v a) (candidatos a)).1) := by
  intro a
  rw [busqueda]
  refine ⟨?_,cobertura a⟩
  rintro ⟨b,_,h⟩; exact ⟨b,h⟩

theorem coste_arbitrario (n : Nat) :
    buscar id (List.replicate n false ++ [true]) = (true,n+1) ∧
    buscar id (true :: List.replicate n false) = (true,1) := by
  constructor
  · induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.replicate_succ,List.cons_append,buscar,if_neg (by decide),ih]
  · rfl

/- Modelo abstracto de ejecución acotada. corre e x t indica que el
   programa e se detuvo en la entrada x en a lo sumo t pasos.
   La hipótesis de compilación solo pide realizar el complemento del
   decisor candidato como dominio de parada de un programa del modelo.
   No se presupone una enumeración de todas las funciones de Lean. -/
def diagonal (corre : Nat → Nat → Nat → Bool) (x : Nat) :=
  certificado (corre x) x

def compilaNegacion (corre : Nat → Nat → Nat → Bool) (d : Nat → Bool) :=
  ∃ e, ∀ x, certificado (corre e) x ↔ d x = false

theorem no_decisor (corre : Nat → Nat → Nat → Bool) (d : Nat → Bool)
    (programable : compilaNegacion corre d) : ¬ decideBien (diagonal corre) d := by
  obtain ⟨e,h⟩ := programable
  intro k
  have a : d e = true ↔ d e = false := (k e).trans (h e)
  cases u : d e with
  | true => exact Bool.noConfusion (u.symm.trans (a.mp u))
  | false => exact Bool.noConfusion ((a.mpr u).symm.trans u)

-- Ejemplo elemental de límite de una búsqueda truncada.
theorem tarde (n : Nat) :
    certificado (fun a b : Nat => decide (a = b)) (n+1) ∧
    ∀ b : Nat, b ≤ n → decide (n+1 = b) = false := by
  refine ⟨⟨n+1,decide_eq_true rfl⟩,?_⟩
  intro b h
  exact decide_eq_false (by omega)

end Sistemas

namespace Sistemas
variable {A : Type}

-- Reconocimiento por etapas. Una instancia negativa puede no terminar.
def etapa (v : A → Nat → Bool) (a : A) : Nat → Bool
  | 0 => v a 0
  | n+1 => etapa v a n || v a (n+1)

theorem prefijo (v : A → Nat → Bool) (a : A) (n : Nat) :
    etapa v a n = true ↔ ∃ k, k ≤ n ∧ v a k = true := by
  induction n with
  | zero =>
    refine ⟨fun h => ⟨0,Nat.le_refl _,h⟩,?_⟩
    rintro ⟨k,h,e⟩
    have : k = 0 := by omega
    subst k; exact e
  | succ n ih =>
    rw [etapa,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨k,h,e⟩ | h)
      · exact ⟨k,Nat.le.step h,e⟩
      · exact ⟨n+1,Nat.le_refl _,h⟩
    · rintro ⟨k,h,e⟩
      by_cases d : k = n+1
      · subst k; exact .inr e
      exact .inl ⟨k,by omega,e⟩

theorem semidecision (v : A → Nat → Bool) (a : A) :
    certificado v a ↔ ∃ n, etapa v a n = true := by
  constructor
  · rintro ⟨k,h⟩; exact ⟨k,(prefijo v a k).mpr ⟨k,Nat.le_refl _,h⟩⟩
  · rintro ⟨n,h⟩
    obtain ⟨k,_,e⟩ := (prefijo v a n).mp h
    exact ⟨k,e⟩

theorem ejemplo_topo : topo conflicto.dep (fun b => if b then 1 else 0) := by
  constructor
  · intro a b; cases a <;> cases b <;> decide
  · intro a b h
    change a = false ∧ b = true at h
    rw [h.1,h.2]; decide

end Sistemas

/-! ## Análisis formal de los fundamentos de la propuesta de Light

La representación de CNF y la forma de contar ocurrencias son elecciones
explícitas de modelización. Las reglas siguientes son reglas de resolución
estándar, no una identificación de la gramática privada del autor.
-/
namespace LightAnalysis

abbrev Literal := Nat × Bool
abbrev Clause := List Literal
abbrev CNF := List Clause
abbrev Assignment := Nat → Bool

def LiteralHolds (v : Assignment) (l : Literal) : Prop := v l.1 = l.2

def ClauseHolds (v : Assignment) : Clause → Prop
  | [] => False
  | l :: rest => LiteralHolds v l ∨ ClauseHolds v rest

def Holds (v : Assignment) : CNF → Prop
  | [] => True
  | c :: rest => ClauseHolds v c ∧ Holds v rest

def Satisfiable (F : CNF) : Prop := ∃ v, Holds v F

def Unsatisfiable (F : CNF) : Prop := ¬ Satisfiable F

def size (F : CNF) : Nat := (F.map List.length).foldl (· + ·) 0

def occurrences (F : CNF) (x : Nat) : Nat :=
  (F.map (fun c => (c.filter (fun l => l.1 == x)).length)).foldl (· + ·) 0

/-- Interpretación provisional de 3-3-CNF: cláusulas de hasta tres literales. -/
def ThreeThree (F : CNF) : Prop :=
  (∀ c, c ∈ F → c.length ≤ 3) ∧ (∀ x, occurrences F x ≤ 3)

theorem clause_append (v : Assignment) (a b : Clause) :
    ClauseHolds v (a ++ b) ↔ ClauseHolds v a ∨ ClauseHolds v b := by
  induction a with
  | nil => simp [ClauseHolds]
  | cons l rest ih => simp [ClauseHolds, ih, or_assoc]

theorem holds_append (v : Assignment) (F G : CNF) :
    Holds v (F ++ G) ↔ Holds v F ∧ Holds v G := by
  induction F with
  | nil => simp [Holds]
  | cons c rest ih => simp [Holds, ih, and_assoc]

theorem holds_of_mem (v : Assignment) (F : CNF) (c : Clause)
    (h : Holds v F) (hm : c ∈ F) : ClauseHolds v c := by
  induction F with
  | nil => simp at hm
  | cons d rest ih =>
    rcases List.mem_cons.mp hm with he | hr
    · subst c
      exact h.1
    · exact ih h.2 hr

/-- La regla local de resolución conserva verdad. -/
theorem resolution_sound (v : Assignment) (x : Nat) (a b : Clause)
    (ha : ClauseHolds v ((x, true) :: a))
    (hb : ClauseHolds v ((x, false) :: b)) :
    ClauseHolds v (a ++ b) := by
  change (v x = true ∨ ClauseHolds v a) at ha
  change (v x = false ∨ ClauseHolds v b) at hb
  apply (clause_append v a b).mpr
  rcases ha with ht | ha
  · rcases hb with hf | hb
    · exact False.elim (Bool.noConfusion (ht.symm.trans hf))
    · exact Or.inr hb
  · exact Or.inl ha

/-- Regla de factoring (eliminación de literales repetidos). -/
theorem factor_sound (v : Assignment) (l : Literal) (c : Clause)
    (h : ClauseHolds v (l :: l :: c)) : ClauseHolds v (l :: c) := by
  change LiteralHolds v l ∨ (LiteralHolds v l ∨ ClauseHolds v c) at h
  exact h.elim Or.inl id

/-- Árbol de resolución con cláusulas iniciales y pivotes explícitos.
    La representación no especifica un procedimiento de búsqueda. -/
inductive ResolutionTree (F : CNF) : Clause → Type where
  | leaf {c : Clause} : c ∈ F → ResolutionTree F c
  | resolve {x : Nat} {a b : Clause} :
      ResolutionTree F ((x, true) :: a) →
      ResolutionTree F ((x, false) :: b) → ResolutionTree F (a ++ b)
  | factor {l : Literal} {c : Clause} :
      ResolutionTree F (l :: l :: c) → ResolutionTree F (l :: c)

def ResolutionTree.nodes {F : CNF} {c : Clause} : ResolutionTree F c → Nat
  | .leaf _ => 1
  | .resolve p q => 1 + p.nodes + q.nodes
  | .factor p => 1 + p.nodes

/-- Corrección global del árbol por inducción en sus inferencias. -/
theorem tree_sound {F : CNF} {c : Clause} (p : ResolutionTree F c)
    (v : Assignment) (hv : Holds v F) : ClauseHolds v c := by
  induction p with
  | leaf h => exact holds_of_mem v F _ hv h
  | resolve p q hp hq => exact resolution_sound v _ _ _ hp hq
  | factor p hp => exact factor_sound v _ _ hp

/-- Una refutación válida implica UNSAT. No implica que encontrarla sea fácil. -/
theorem refutation_sound {F : CNF} (p : ResolutionTree F []) :
    Unsatisfiable F := by
  intro h
  obtain ⟨v, hv⟩ := h
  exact tree_sound p v hv

/-! ### Extensiones: e ↔ (a ∨ b), con variables frescas. -/

def neg (l : Literal) : Literal := (l.1, !l.2)

def extensionClauses (e : Nat) (a b : Literal) : CNF :=
  [[(e, false), a, b], [(e, true), neg a], [(e, true), neg b]]

def Fresh (F : CNF) (e : Nat) : Prop :=
  ∀ c, c ∈ F → ∀ l, l ∈ c → l.1 ≠ e

def update (v : Assignment) (e : Nat) (value : Bool) : Assignment :=
  fun x => if x = e then value else v x

theorem clause_congr_on (v w : Assignment) (c : Clause)
    (h : ∀ l, l ∈ c → v l.1 = w l.1) :
    ClauseHolds v c ↔ ClauseHolds w c := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    have he := h l (by simp)
    have hr : ∀ k, k ∈ rest → v k.1 = w k.1 := by
      intro k hk
      exact h k (List.mem_cons.mpr (Or.inr hk))
    simp only [ClauseHolds, LiteralHolds, he, ih hr]

theorem holds_congr_on (v w : Assignment) (F : CNF)
    (h : ∀ c, c ∈ F → ∀ l, l ∈ c → v l.1 = w l.1) :
    Holds v F ↔ Holds w F := by
  induction F with
  | nil => rfl
  | cons c rest ih =>
    have hc := clause_congr_on v w c (h c (by simp))
    have hr : ∀ d, d ∈ rest → ∀ l, l ∈ d → v l.1 = w l.1 := by
      intro d hd l hl
      exact h d (List.mem_cons.mpr (Or.inr hd)) l hl
    simp only [Holds, hc, ih hr]

/-- Las tres cláusulas expresan exactamente la definición de extensión. -/
theorem extension_truth_table (v : Assignment) (e : Nat) (a b : Literal) :
    Holds v (extensionClauses e a b) ↔
      v e = ((v a.1 == a.2) || (v b.1 == b.2)) := by
  rcases a with ⟨x, sx⟩
  rcases b with ⟨y, sy⟩
  cases sx <;> cases sy <;> cases hx : v x <;> cases hy : v y <;>
    cases he : v e <;>
      simp [extensionClauses, neg, Holds, ClauseHolds, LiteralHolds, hx, hy, he]

/-- Una extensión fresca conserva satisfacibilidad en ambas direcciones. -/
theorem extension_conservative (F : CNF) (e : Nat) (a b : Literal)
    (hf : Fresh F e) (ha : a.1 ≠ e) (hb : b.1 ≠ e) :
    Satisfiable (F ++ extensionClauses e a b) ↔ Satisfiable F := by
  constructor
  · rintro ⟨v, hv⟩
    exact ⟨v, ((holds_append v F _).mp hv).1⟩
  · rintro ⟨v, hv⟩
    let w := update v e ((v a.1 == a.2) || (v b.1 == b.2))
    have hF : Holds w F := by
      apply (holds_congr_on v w F ?_).mp hv
      intro c hc l hl
      simp [w, update, hf c hc l hl]
    have hE : Holds w (extensionClauses e a b) := by
      apply (extension_truth_table w e a b).mpr
      simp [w, update, ha, hb]
    exact ⟨w, (holds_append w F _).mpr ⟨hF, hE⟩⟩

/-- Secuencias de extensiones válidas. La frescura se exige en cada etapa. -/
inductive Extensions : CNF → CNF → Type where
  | refl (F : CNF) : Extensions F F
  | step {F G : CNF} (p : Extensions F G) (e : Nat) (a b : Literal) :
      Fresh G e → a.1 ≠ e → b.1 ≠ e →
      Extensions F (G ++ extensionClauses e a b)

def Extensions.count {F G : CNF} : Extensions F G → Nat
  | .refl _ => 0
  | .step p _ _ _ _ _ _ => p.count + 1

theorem extensions_conservative {F G : CNF} (p : Extensions F G) :
    Satisfiable G ↔ Satisfiable F := by
  induction p with
  | refl F => exact Iff.rfl
  | step p e a b hf ha hb ih =>
    exact (extension_conservative _ e a b hf ha hb).trans ih

/-- Certificado ER arbóreo. El número de nodos no es una cota de bits. -/
structure ERCertificate (F : CNF) where
  extended : CNF
  extensions : Extensions F extended
  tree : ResolutionTree extended []

def ERCertificate.nodeCost {F : CNF} (p : ERCertificate F) : Nat :=
  p.extensions.count + p.tree.nodes

theorem er_sound {F : CNF} (p : ERCertificate F) : Unsatisfiable F := by
  intro h
  exact refutation_sound p.tree ((extensions_conservative p.extensions).mpr h)

/-! ### Orden de dependencias y compresión

La existencia de un rango topológico impide ciclos. No basta para justificar
las inferencias de una prueba ni para imponer definiciones únicas.
-/

def Topological (edges : List (Nat × Nat)) (rank : Nat → Nat) : Prop :=
  ∀ a b, (a,b) ∈ edges → rank a < rank b

theorem no_self_dependency {edges : List (Nat × Nat)} {rank : Nat → Nat}
    (h : Topological edges rank) (x : Nat) : (x,x) ∉ edges := by
  intro hm
  exact Nat.lt_irrefl _ (h x x hm)

theorem no_two_cycle {edges : List (Nat × Nat)} {rank : Nat → Nat}
    (h : Topological edges rank) (x y : Nat)
    (hxy : (x,y) ∈ edges) : (y,x) ∉ edges := by
  intro hyx
  exact Nat.lt_irrefl _ (Nat.lt_trans (h x y hxy) (h y x hyx))

/-- Objetivo de Light, en la medida débil de nodos y extensiones.
    Una formalización de tamaño en bits debe contabilizar literales e índices. -/
def LinearERBound : Prop :=
  ∃ k : Nat, ∀ F : CNF, ThreeThree F → Unsatisfiable F →
    ∃ p : ERCertificate F, p.nodeCost ≤ k * (size F + 1)

/-! ### Aplicación del método tautológico: distinguir validez y existencia

Se modela la observación de una búsqueda por un certificado opcional.
No se atribuye un algoritmo concreto de búsqueda a Light.
-/

abbrev Observation := (F : CNF) → Option (ERCertificate F)

def SoundObservation (s : Observation) : Prop :=
  ∀ F p, s F = some p → Unsatisfiable F

def CompleteObservation (s : Observation) : Prop :=
  ∀ F, ThreeThree F → Unsatisfiable F → ∃ p, s F = some p

/-- Toda observación que entrega certificados ER auténticos es correcta. -/
theorem observation_sound (s : Observation) : SoundObservation s := by
  intro F p _
  exact er_sound p

/-- La interpretación conjunta conserva la salida y las restricciones. -/
def InterpretationSpace : TautologicalMethod.Component Observation :=
  fun s => SoundObservation s

def CompleteSpace : TautologicalMethod.Component Observation :=
  TautologicalMethod.refineBy InterpretationSpace CompleteObservation

theorem complete_refines_sound :
    TautologicalMethod.Refines CompleteSpace InterpretationSpace :=
  TautologicalMethod.add_constraint_refines _ _

/-- Ejemplo de fórmula insatisfacible que cumple la definición provisional. -/
def contradiction : CNF := [[(0,true)], [(0,false)]]

def contradictionTree : ResolutionTree contradiction [] :=
  .resolve (x := 0) (a := []) (b := [])
    (.leaf (by simp [contradiction])) (.leaf (by simp [contradiction]))

def contradictionCertificate : ERCertificate contradiction :=
  ⟨contradiction, .refl contradiction, contradictionTree⟩

theorem contradiction_unsat : Unsatisfiable contradiction :=
  er_sound contradictionCertificate

theorem contradiction_three_three : ThreeThree contradiction := by
  constructor
  · intro c hc
    simp [contradiction] at hc
    rcases hc with h | h <;> subst c <;> decide
  · intro x
    by_cases h : x = 0
    · subst x
      decide
    · have hn : (0 : Nat) ≠ x := fun he => h he.symm
      simp [occurrences, contradiction, hn]

/-- Interpretación correcta que no entrega nunca un certificado.
    Es un contraejemplo a inferir completitud solamente de corrección ER.
    No se afirma que satisfaga la descripción estructural completa de Light. -/
def emptyObservation : Observation := fun _ => none

theorem sound_does_not_imply_complete :
    ∃ s : Observation, InterpretationSpace s ∧ ¬ CompleteObservation s := by
  refine ⟨emptyObservation, observation_sound _, ?_⟩
  intro h
  obtain ⟨p, hp⟩ := h contradiction contradiction_three_three contradiction_unsat
  cases hp

/-- La representación conjunta puede ser no vacía aunque no contenga
    una interpretación completa. Se demuestra no vacuidad del espacio débil. -/
theorem weak_space_inhabited : TautologicalMethod.InhabitedSpec InterpretationSpace :=
  ⟨emptyObservation, observation_sound _⟩

/-- Si se proporciona una búsqueda completa, la existencia de un certificado
    caracteriza UNSAT en la clase. Es una implicación, no una prueba de que
    exista tal búsqueda ni de que sea cuadrática. -/
theorem recognition_iff_unsat (s : Observation) (hc : CompleteObservation s)
    (F : CNF) (h33 : ThreeThree F) :
    (∃ p, s F = some p) ↔ Unsatisfiable F := by
  constructor
  · rintro ⟨p, _⟩
    exact er_sound p
  · exact hc F h33

/-!
## Obligaciones que permanecen abiertas

* Definición exacta de la clase del autor y representación del grafo.
* Gramática concreta y relación entre patrones signados y producciones ER.
* Compresión de toda refutación a tamaño lineal (medida de bits).
* Completitud de la búsqueda de producciones, incluyendo sus decisiones globales.
* Modelo operacional y demostración de una cota cuadrática real.

El método tautológico organiza restricciones y preserva correlaciones; los
teoremas de ambos módulos anteriores no prueban que una especificación
refinada tenga un testigo. Una demostración de P = NP no se sigue de ellos.
-/
end LightAnalysis

/-! ## Correspondencias entre las dos formulaciones abstractas
Estas equivalencias son definicionales. No introducen nuevos supuestos
sobre la existencia o la complejidad de un algoritmo de decisión.
-/
namespace IntegratedMethod
universe u v

theorem refinement_iff {A : Type u} (P Q : A → Prop) :
    TautologicalMethod.Refines P Q ↔ Reconstruccion.refina P Q := Iff.rfl

theorem existence_iff {A : Type u} (P : A → Prop) :
    TautologicalMethod.InhabitedSpec P ↔ Reconstruccion.existe P := Iff.rfl

theorem joint_iff {A : Type u} {B : Type v}
    (P : A → Prop) (Q : B → Prop) (R : A → B → Prop) (p : A × B) :
    TautologicalMethod.joint P Q R p ↔ Reconstruccion.conjunto P Q R p :=
  Iff.rfl

theorem left_projection_iff {A : Type u} {B : Type v}
    (J : A × B → Prop) (a : A) :
    TautologicalMethod.projectLeft J a ↔ Reconstruccion.izq J a := Iff.rfl

theorem right_projection_iff {A : Type u} {B : Type v}
    (J : A × B → Prop) (b : B) :
    TautologicalMethod.projectRight J b ↔ Reconstruccion.der J b := Iff.rfl

end IntegratedMethod
