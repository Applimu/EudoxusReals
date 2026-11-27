
# A formalization of the Eudoxus Real numbers in LE∀N 4
This lean project formalizes the concept of the Eudoxus real numbers, which is a construction of the real numbers directly from the integers. I find this interesting because it does not depend on any definition of the rational numbers for it's construction. <br>

The eudoxus reals are constructed as the set of equivalence classes of a certain type of functions from the integers to the integers. An *Almost Homomorphism* is a function $f$ from the integers to itself such that $f(x + y) - f(x) - f(y)$ is bounded. The interpretation of this is that these functions are "Almost linear functions" because actual linear functions would satisfy $f(x + y) - f(x) - f(y) = 0$. The basic example of an almost homomorphism are the functions of the form $f(x) = \text{floor}(\alpha x)$ where $\alpha \in \mathbb{R}$.

These functions are then said to be *almost equal* if the pointwise distance between functions is bounded i.e. $f(x) - g(x)$ is a bounded functions.


## The structure of the project
- `Int.lean` - Lemmas about the `Int` type that make certain things more convenient.
- `Bounded.lean` - Defines what it means for functions `Int → Int` to be bounded, and basic lemmas about them.
- `AlmostHomomorphism.lean` - Contains the definition of an almost homomorphism, and all of the lemmas necessary to construct the real numbers.
- `Basic.lean` - Uses all of the files above to define the real numbers in terms of almost homomorphisms. 
- `Order.lean` - Contains predicates about 
