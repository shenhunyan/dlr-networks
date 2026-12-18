import Lake
open Lake DSL

package «dlr» where
  leanOptions := #[⟨`autoImplicit, false⟩]

@[default_target]
lean_lib «DLR» where
  roots := #[`DLR]
