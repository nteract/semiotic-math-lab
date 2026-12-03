import Grounding
import Lean.Data.Json

open ChartGrounding Lean

private def jsGuard (g : Guard) : String :=
  let js : Connectives String String := ⟨
    fun a => "!" ++ a,
    fun a b => "(" ++ a ++ " && " ++ b ++ ")",
    fun a b => "(" ++ a ++ " || " ++ b ++ ")",
    fun a b => a ++ " < " ++ b⟩
  g.expression js ⟨"sameSource", "complete", "needsComplete", "matched", "required", "numeric", "needsNumeric"⟩

private def wire : Decision → String
  | .staleSource => "stale-source"
  | .incomplete => "incomplete"
  | .notFound => "not-found"
  | .nonNumeric => "non-numeric"
  | .answered => "answered"

private def moduleSource : String := String.intercalate "\n" <|
  ["export function groundingDecision({ sameSource, complete, needsComplete, matched, required, numeric, needsNumeric }) {"] ++
  rules.map (fun (g, d) => "  if (" ++ jsGuard g ++ ") return \"" ++ wire d ++ "\"") ++
  ["  return \"" ++ wire .answered ++ "\"", "}", ""]

private def cases : Array Json := Id.run do
  let mut out := #[]
  let bits := [false, true]
  -- Include equal, deficient and surplus counts, large safe JS integers, and all Boolean flags.
  let counts := [0, 1, 2, 9007199254740990, 9007199254740991]
  for s in bits do
    for c in bits do
      for g in bits do
        for q in bits do
          for m in counts do
            for r in counts do
              for n in counts do
                let o : Observation := ⟨s, c, g, m, r, n, q⟩
                out := out.push (Json.arr #[toJson s, toJson c, toJson g, toJson q, toJson m, toJson r, toJson n, toJson (wire (assess o))])
  return out

def main (args : List String) : IO UInt32 := do
  match args with
  | [] => IO.print moduleSource
  | ["--cases"] => IO.println (toJson cases).compress
  | _ => return 2
  return 0
