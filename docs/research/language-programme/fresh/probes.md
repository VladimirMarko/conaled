# Withheld entry observations

Columns give x, y, original answer and extended answer. A dash is the empty word. Recheck the original after extension.

| x | y | Two peels | Cut |
|---|---|---|---|
| - | - | - | - |
| - | 1 | 11 | 1 |
| - | 101 | 101101 | 10 |
| 0 | - | 0 | 00 |
| 1 | 0 | 01 | 01 |
| 0 | 11 | 110 | 010 |
| 10 | - | 100 | 010 |
| 00 | 1 | 0010 | 001 |
| 000 | 00 | 0000000 | 00000000 |
| 010 | 1 | 001110 | 100010 |
| 0110 | 01 | 100101110 | 001010110 |
| 1011 | 0 | 11100011 | 11001011 |
| 001 | - | 10001 | 00 |
| 11001 | 111 | 001111111001 | 001111111001 |
| 01 | 1 | 0111 | 0101 |
| 10 | 1 | 1010 | 1010 |
| 01 | 10 | 01101 | 00101 |

For both parsers reject a missing second argument, an extra argument and 0102 in either word. Check the first proof includes arbitrary valuations with both extended scopes in use. For cut check the failure branch can distinguish its subject from either free input. In the row 0110 with 01, first versus last delimiter gives a different answer.
