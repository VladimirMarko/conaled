# Cut at the first one

Keep the previous language, entry and checks. Add a word case operation called cut. Evaluate its subject in the current context. If there is no one bit, give its failure branch one fresh binding for the whole inspected word. Otherwise give its success branch two fresh bindings for the prefix before the first one and the suffix after that one. Exclude the delimiter itself. Both branches keep all outer variables, and neither branch sees the other's bindings. Return only the selected branch value. The delimiter may occur at either end. Later ones remain in the suffix.

Extend the independent meaning and agreement for all open terms. Add a second typed entry with the same parser and display. Cut the concatenation of x and y. On failure with word z return z followed by x. On success with prefix a and suffix b, peel b. For an empty suffix return a followed by y. Otherwise, with head h and tail t, return t, a, h and x in that order, concatenated. The new entry must execute this term with its agreement proof.

On 01 and 10 the subject is 0110. Cutting it gives 0 and 10. The answer is 00101. On 0 and 00 expect 0000.
