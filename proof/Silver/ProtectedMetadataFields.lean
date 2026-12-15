module

public import Silver.ApplicationPackageUnitObjectTypes

@[expose] public section

namespace Silver.Packages.ProtectedObjects.Specification.MetadataFields
open PackageBindings

/-- The protected name slot has the same native source-span bounds as every
other stored declaration name. -/
theorem owner {info : Metadata} (typed : info.Typed) (name : NameSpan) (named : name.Typed) :
    ({info with protectedObject := name} : Metadata).Typed := by
  rcases typed with ⟨a,b,c,d,e,f,g,h,i,j,k,l,_,n,o,p,q,r,s,t⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,named,n,o,p,q,r,s,t⟩

theorem spec_end {info : Metadata} (typed : info.Typed) (name : NameSpan) (named : name.Typed) :
    ({info with protectedSpecEnd := name} : Metadata).Typed := by
  rcases typed with ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,_,o,p,q,r,s,t⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,named,o,p,q,r,s,t⟩

theorem routines {info : Metadata} (typed : info.Typed) :
    ({info with protectedRoutineCount := info.routines.length} : Metadata).Typed := by
  rcases typed with ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,_,t⟩
  exact ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,r,f,t⟩

/-- An accepted private initializer appends one typed row and records the exact
new private-prefix length. The executable capacity test supplies room. -/
theorem append_cell {info : Metadata} (typed : info.Typed) (item : PackageBindings.StateDeclaration)
    (itemTyped : item.Typed) (room : info.states.length < maxStates) :
    ({info with states := info.states ++ [item], protectedStateCount := (info.states ++ [item]).length} : Metadata).Typed := by
  rcases typed with ⟨a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,q,_,s,t⟩
  have bound : (info.states ++ [item]).length ≤ maxStates := by
    simp only [List.length_append, List.length_singleton]
    omega
  refine ⟨a,b,c,d,bound,f,g,h,i,?_,k,l,m,n,o,p,q,bound,s,t⟩
  intro value member
  rcases List.mem_append.mp member with prior | added
  · exact j value prior
  · cases List.mem_singleton.mp added
    exact itemTyped

end Silver.Packages.ProtectedObjects.Specification.MetadataFields
