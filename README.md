
# A formalization of the Eudoxus Real numbers in Lean
This lean project formalizes the concept of the [Eudoxus real numbers](https://arxiv.org/abs/2310.04534), which is a construction of the real numbers directly from the integers. I find this interesting because it does not depend on any definition of the rational numbers for it's construction.

The eudoxus reals are constructed as the set of equivalence classes of a certain class of functions on the integers. An *Almost Homomorphism* is a function $f$ from the integers to itself such that $f(x + y) - f(x) - f(y)$ is bounded. The interpretation of this is that these functions are "Almost linear functions" because actual linear functions would satisfy $f(x + y) - f(x) - f(y) = 0$. The basic example of an almost homomorphism are the functions of the form $f(x) = \text{floor}(\alpha x)$ where $\alpha \in \mathbb{R}$.

These functions are then said to be *almost equal* if the pointwise distance between functions is bounded i.e. $f(x) - g(x)$ is a bounded function. This is the equivalence relation between these almost homomorphisms, which together builds the set eudoxus real numbers.

Addition is given by pointwise addition of integer functions, multiplication is given by composition of these functions, and a function is said to be positive when it eventually exceeds any bound to the right.


## The structure of the project
- `Int.lean` - Lemmas about the `Int` type that make certain things more convenient.
- `Bounded.lean` - Defines what it means for functions `Int → Int` to be bounded, and basic lemmas about them.
- `AlmostHomomorphism.lean` - Contains the definition of an almost homomorphism, and most basic lemmas surrounding almost homomorphisms.
- `Order.lean` - Contains predicates and theorems about positive functions.
- `Basic.lean` - Uses all of the files above to define the real numbers in terms of almost homomorphisms. 

## Other notes
This project does not depend on Mathlib, and no LLMs were used in the creation of this code. 

This project is a formalization of the paper by AJ Kumar, Reese Long, Andrew Tung, and Ivan Wong's *The Eudoxus Reals* (2023), but there are deviations between the proofs of the theorems in the paper and the proofs in this repository.
