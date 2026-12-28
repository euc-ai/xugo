# numbered_words — the tensor of N numbered words with values on legs, and the bound on a part of its letters shared with a tensor

The tensor of N numbered words stands on legs placed in the plane: at the word n the leg j shows the label of a value below a bound. The chapter prices it under a tensor functional and bounds a part of its letters shared with another tensor (`SharedLettersPartBound`).

## Members

### Words with values on legs ([word_values.go](word_values.go), [shared_bound.go](shared_bound.go))

N numbered words stand on legs placed in the plane: at the word n the leg j shows the label of a value f(j, n) below a bound q(j), and the tensor of the words has the coefficient one at the words and zero elsewhere.

| Member | Statement |
|---|---|
| `WordValuesOn` | The tensor of N > 0 numbered words on k legs, the values below their bounds, is a nonzero tensor on the legs over a field. |
| `WordValuesStep` | The words on k + 1 legs are the words on k legs with the leg k carrying the label of its value, read off a leg below k that shows the number of the word. |
| `WordValuesStart` | The N > 0 words on two legs that both show the number of the word, placed in the plane, are priced by a tensor functional at the width of the two sites times log N. |
| `WordValuesFreeLeg` | Where a leg below k stands at the site of the leg k and shows the number of the word, the functional at the words on k + 1 legs is at most the functional at the words on k legs. |
| `WordValuesTap` | Let the leg 0 show the number of the word, and let the leg k show a value that some leg below k shows at every site of a nonempty set Z. Then the functional at the words on k + 1 legs is at most the functional at the words on k legs plus the growth of the width from Z to Z with the site of the leg k, times the logarithm of the bound of the value. |
| `WordValuesTaps` | Let the leg 0 show the number of the word, let a leg below k show a value below Q at every site of a nonempty set Z, and let c further legs show that value. Then the functional at the words on k + c legs is at most the functional at the words on k legs plus the growth of the width from Z to Z with the sites of the c legs, times log Q. |
| `WordValuesBlocks` | Let the legs 0 and 1 show the number of the word and be followed by blocks of legs, the block i showing one value of the word, below Q(i), on all its legs, its first two legs at the sites of the legs 0 and 1. Then the functional at the words on all the legs is at most the functional at the words on the legs 0 and 1 plus, summed over the blocks, the growth of the width from the sites of the first two legs of the block to the sites of all its legs, times log Q(i). |
| `WordValuesIndicatorBound` | Let N > 0 words show a label at each site of a finite nonempty set J of the plane and stand on legs placed in J, such that two words showing one label at the site of a leg have the same value on that leg, and two words with the same values on all the legs at a site show one label there. Then the functional at the tensor of the labels is at most the functional at the words on the legs grouped at their sites. |
| `WordValuesSharedBound` | Let N > 0 words carry a label at each site of a finite set J of the plane, the labels at u and the labels at v each telling the words apart, and let the word have M values, the value i below Q(i) and shown exactly at the sites of a set S(i) ⊆ J that holds u. Then the functional at the tensor of the labels is at most the distance of u and v times log N plus, summed over the values, the width of S(i) less that of u with v, or of u alone where v is not in S(i), times log Q(i). |
| `SharedLettersPartBound` | The tensor sharing the letters of a nonempty set P of words, the letter of the variable i at the sites Z(i) and a value g at the sites Y, all in a finite set of the plane, is worth at most the sum of the widths of the Z(i) times the logarithm of the alphabet's size, plus the width of Y times the logarithm of the size of P, less the distance of two points u, v of every Z(i), u also in Y, times log(1/σ), σ the share of P among all the words. |
