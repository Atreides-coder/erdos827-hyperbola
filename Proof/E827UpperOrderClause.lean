module

public import Init

/-! The signed literal lists used by the ordinary-chamber certificate. -/

@[expose] public section

namespace E827Upper.Ordinary

/-- A clause is satisfied when one variable has its required polarity. -/
abbrev ListClause (α : Type u) := List (α × Bool)

def ListClause.eval (p : α → Bool) (clause : ListClause α) : Bool :=
  clause.any fun lit => p lit.1 == lit.2

@[simp] theorem ListClause.eval_nil (p : α → Bool) : ListClause.eval p [] = false := rfl

@[simp] theorem ListClause.eval_cons (p : α → Bool) (v : α × Bool) (vs : ListClause α) :
    ListClause.eval p (v :: vs) = (p v.1 == v.2 || ListClause.eval p vs) := rfl

/-- An ordinary-chamber certificate is an array of disjunctive clauses. -/
structure ClauseFormula (α : Type u) where
  clauses : Array (ListClause α)

def ClauseFormula.eval (p : α → Bool) (f : ClauseFormula α) : Bool :=
  f.clauses.all fun c => c.eval p

def ClauseFormula.Unsat (f : ClauseFormula α) : Prop := ∀ p, f.eval p = false

end E827Upper.Ordinary
