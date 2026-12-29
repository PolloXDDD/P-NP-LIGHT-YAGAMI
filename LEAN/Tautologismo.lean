import Init

/-!
# Tautologismo. Un modelo mínimo

Una totalidad es un predicado de pertenencia. El tipo fija el universo de
posibilidades. La lógica de Lean sirve para razonar sobre el modelo.
Dentro del modelo, la negación intercambia signos de evidencia.

Las equivalencias entre totalidades son puntuales. Ninguna operación
requiere escoger un representante, enumerar el dominio o decidir la pertenencia.
-/
namespace Tautologismo
universe u v w
abbrev Total (A : Type u) := A → Prop
variable {A : Type u} {B : Type v} {C : Type w}

def todo : Total A := fun _ => True
def misma (X Y : Total A) := ∀ a, X a ↔ Y a
def incluida (X Y : Total A) := ∀ a, X a → Y a

-- 1. La identidad expresa reflexividad. No proporciona un habitante.
theorem identidad (X : Total A) : X = X := rfl
theorem tautologia (X : Total A) : incluida X X := fun _ h => h

-- 2, 4 y 5. Una familia de componentes es a su vez una totalidad.
def reunir (F : Total (Total A)) : Total A := fun a => ∃ X, F X ∧ X a
def partes (X : Total A) : Total (Total A) := fun Y => incluida Y X

-- Reunir es la menor totalidad que contiene a todos los componentes.
theorem union_minima (F : Total (Total A)) (Y : Total A) :
    incluida (reunir F) Y ↔ ∀ X, F X → incluida X Y := by
  constructor
  · exact fun h X f a p => h a ⟨X,f,p⟩
  · rintro h a ⟨X,f,p⟩
    exact h X f a p

-- El objeto completo se recupera sin privilegiar una interpretación.
theorem recomponer (X : Total A) : misma (reunir (partes X)) X := by
  intro a
  constructor
  · rintro ⟨Y,h,p⟩
    exact h a p
  · exact fun p => ⟨X,tautologia X,p⟩

-- 6. Extrapolación mediante imagen y composición de relaciones.
def imagen (R : A → B → Prop) (X : Total A) : Total B :=
  fun b => ∃ a, X a ∧ R a b

def componer (R : A → B → Prop) (S : B → C → Prop) (a : A) (c : C) :=
  ∃ b, R a b ∧ S b c

theorem encadenar (R : A → B → Prop) (S : B → C → Prop) (X : Total A) :
    misma (imagen S (imagen R X)) (imagen (componer R S) X) := by
  intro c
  constructor
  · rintro ⟨b,⟨a,p,q⟩,r⟩
    exact ⟨a,p,b,q,r⟩
  · rintro ⟨a,p,b,q,r⟩
    exact ⟨b,⟨a,p,q⟩,r⟩

theorem imagen_union (R : A → B → Prop) (F : Total (Total A)) (b : B) :
    imagen R (reunir F) b ↔ ∃ X, F X ∧ imagen R X b := by
  constructor
  · rintro ⟨a,⟨X,h,p⟩,q⟩
    exact ⟨X,h,a,p,q⟩
  · rintro ⟨X,h,a,p,q⟩
    exact ⟨a,⟨X,h,p⟩,q⟩

-- Ejemplo. Dos cambios de polaridad inducen la relación identidad.
theorem dos_cambios (a b : Bool) :
    componer (fun x y => y = !x) (fun y z => z = !y) a b ↔ b = a := by
  constructor
  · rintro ⟨y,rfl,rfl⟩
    cases a <;> rfl
  · rintro rfl
    exact ⟨!b,rfl,by cases b <;> rfl⟩

/- 3. Semántica de cuatro valores de tipo Belnap–Dunn.
   Un valor es la totalidad de sus signos posibles. El signo true aporta
   apoyo y false aporta rechazo. Cada pertenencia es una proposición
   de Lean. El rechazo es independiente de la ausencia de apoyo. -/
abbrev Valor := Total Bool
def signos (p q : Prop) : Valor
  | true => p
  | false => q

def ambos : Valor := todo
def ninguno : Valor := fun _ => False
def positivo : Valor := signos True False
def negativo : Valor := signos False True

def negar (x : Valor) : Valor := fun b => x (!b)
def conj (x y : Valor) : Valor := signos (x true ∧ y true) (x false ∨ y false)
def disy (x y : Valor) : Valor := signos (x true ∨ y true) (x false ∧ y false)

theorem doble_negacion (x : Valor) : misma (negar (negar x)) x := by
  intro b; cases b <;> exact Iff.rfl

theorem de_morgan (x y : Valor) :
    misma (negar (conj x y)) (disy (negar x) (negar y)) := by
  intro b; cases b <;> exact Iff.rfl

-- Una proposición convencional aporta su prueba o su refutación.
def clasica (P : Prop) : Valor := signos P (¬ P)

theorem fidelidad (P : Prop) :
    (clasica P true ↔ P) ∧ (clasica P false ↔ ¬ P) ∧
    ¬ (clasica P true ∧ clasica P false) :=
  ⟨Iff.rfl,Iff.rfl,fun h => h.2 h.1⟩

-- Pertenecer a un espacio de hipótesis no hace verdadera la hipótesis.
theorem posibilidad : (todo : Total Prop) False ∧ ¬ False :=
  ⟨trivial,fun h => h⟩

-- Una pregunta convencional evaluada sobre la totalidad de mundos.
def observar (X : Total A) (P : A → Prop) : Valor :=
  imagen (fun a b => clasica (P a) b) X

theorem conflicto (X : Total A) (P : A → Prop) :
    (observar X P true ∧ observar X P false) ↔
    ∃ a b, X a ∧ X b ∧ P a ∧ ¬ P b ∧ a ≠ b := by
  constructor
  · rintro ⟨⟨a,h,p⟩,⟨b,k,q⟩⟩
    exact ⟨a,b,h,k,p,q,fun e => q (e ▸ p)⟩
  · rintro ⟨a,b,h,k,p,q,_⟩
    exact ⟨⟨a,h,p⟩,⟨b,k,q⟩⟩

-- Agregar antes de combinar puede perder la identidad de los mundos.
theorem dos_mundos :
    let P := fun b : Bool => b = true
    let x := observar todo P
    conj x (negar x) true ∧ ¬ observar todo (fun b => P b ∧ ¬ P b) true := by
  intro P x
  constructor
  · exact ⟨⟨true,trivial,rfl⟩,⟨false,trivial,fun e => Bool.noConfusion e⟩⟩
  · rintro ⟨b,_,h⟩
    exact h.2 h.1

/- Consecuencia semántica. Una valoración asigna totalidades de signos
   a los átomos. Una conclusión se sigue si conserva el apoyo en toda
   valoración que apoya todas las premisas, incluso las conflictivas. -/
abbrev Enunciado (A : Type u) := (A → Valor) → Valor
def implica (G : Total (Enunciado A)) (q : Enunciado A) :=
  ∀ v, (∀ p, G p → p v true) → q v true

def par (p q : Enunciado A) : Total (Enunciado A) :=
  fun r => r = p ∨ r = q

theorem introduccion (p q : Enunciado A) :
    implica (par p q) (fun v => conj (p v) (q v)) :=
  fun _ h => ⟨h p (.inl rfl),h q (.inr rfl)⟩

-- Dos átomos. El primero tiene ambos signos y el segundo solo rechazo.
theorem no_explosion :
    ¬ implica (par (fun v : Bool → Valor => v true)
                   (fun v => negar (v true))) (fun v => v false) := by
  intro h
  let v : Bool → Valor := fun b => if b then ambos else negativo
  apply h v
  rintro p (rfl | rfl) <;> exact trivial

/- 7. Autorreferencia tipada. Un sistema de ecuaciones sobre sus propios
   valores se interpreta por la totalidad de sus soluciones. Una ecuación
   puede volver a mencionar el mismo índice. No se postula un predicado
   universal de verdad ni la existencia de soluciones para toda ecuación. -/
def modelos (reglas : A → Enunciado A) : Total (A → Valor) :=
  fun v => ∀ i, misma (v i) (reglas i v)

-- El enunciado único dice «mi valor es mi propia negación».
def circular : Unit → Enunciado Unit := fun i v => negar (v i)

theorem punto_fijo (v : Unit → Valor) :
    modelos circular v ↔ (v () true ↔ v () false) := by
  constructor
  · exact fun h => h () true
  · intro h i b
    cases i
    cases b
    · exact h.symm
    · exact h

theorem autorreferencia :
    modelos circular (fun _ => ambos) ∧ modelos circular (fun _ => ninguno) ∧
    ¬ modelos circular (fun _ => positivo) ∧ ¬ modelos circular (fun _ => negativo) :=
  ⟨(punto_fijo _).mpr Iff.rfl,(punto_fijo _).mpr Iff.rfl,
   fun h => (h () true).mp trivial,fun h => (h () false).mp trivial⟩

end Tautologismo
#print axioms Tautologismo.identidad
#print axioms Tautologismo.tautologia
#print axioms Tautologismo.union_minima
#print axioms Tautologismo.recomponer
#print axioms Tautologismo.encadenar
#print axioms Tautologismo.imagen_union
#print axioms Tautologismo.dos_cambios
#print axioms Tautologismo.doble_negacion
#print axioms Tautologismo.de_morgan
#print axioms Tautologismo.fidelidad
#print axioms Tautologismo.posibilidad
#print axioms Tautologismo.conflicto
#print axioms Tautologismo.dos_mundos
#print axioms Tautologismo.introduccion
#print axioms Tautologismo.no_explosion
#print axioms Tautologismo.punto_fijo
#print axioms Tautologismo.autorreferencia
