/-
One request of the revision 2 reader. Taking the reader and reading its
checkpoint are separate effects so that a closed reader never needs to
consult the checkpoint. Only release makes another request possible.
-/
import Cylor.Receive

namespace Cylor.Host

inductive Received where
  | decision (d : Reader.Decision)
  /-- A write was not confirmed. After an acceptance the reader is closed,
  since the shelf may hold either checkpoint. Reopen it from the shelf. -/
  | storageError
  /-- The reader closed earlier, or another request is running. -/
  | closed

end Cylor.Host

namespace Cylor.Reader

open Host

inductive Program (α : Type) where
  | done (reply : α)
  | take (next : Bool → Program α)
  | read (next : Checkpoint → Program α)
  | check (c : Checkpoint) (r : Record) (d : Delivery) (next : Checkpoint × Decision → Program α)
  | save (image : Stored) (next : Bool → Program α)
  | keep (evidence : Evidence) (next : Bool → Program α)
  | restore (image : Stored) (next : Option Checkpoint → Program α)
  | install (c : Checkpoint) (next : Program α)
  | release (next : Program α)

namespace Program

def receive (cfg : Config) (r : Record) (d : Delivery) : Program Received :=
  .take fun
    | false => .done .closed
    | true => .read fun c => .check c r d fun
      | (next, .accept kind e) => .save (Reader.save cfg next) fun
        | true => .install next (.release (.done (.decision (.accept kind e))))
        | false => .done .storageError
      | (_, .conflict evidence) => .keep evidence fun
        | true => .release (.done (.decision (.conflict evidence)))
        | false => .release (.done .storageError)
      | (_, .reject reason) => .release (.done (.decision (.reject reason)))

def current : Program (Option Checkpoint) :=
  .take fun
    | false => .done none
    | true => .read fun c => .release (.done (some c))

/-- Run only on a fresh reader. Authenticate the supplied image before
making its checkpoint available. -/
def reopen (image : Stored) : Program Bool :=
  .restore image fun
    | none => .done false
    | some c => .install c (.release (.done true))

end Program
end Cylor.Reader
