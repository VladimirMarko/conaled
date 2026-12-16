# Halving registers

Use natural numbers as values. Expressions are variables, mix and unpack. The two operands of mix introduce no names. Its value on u and v is twice u plus v. Unpack has two operands. Evaluate the source with no new names. In the body bind two fresh slots, first the quotient on division of the source by two, then its remainder modulo two. Keep every earlier variable available. Return the body value. Every source, operand and body can itself be an expression. Slots are local to their operand.

Give an independent specification and an executable realization. Prove their agreement on arbitrary open terms under every valuation. Connect this to a checked entry that runs a selected term, with a proof for all input pairs. Two aliases of the same interpreter or a hand calculation for the selected inputs alone will not suffice.

Let x and y be the lengths of the two words read by the supplied pair parser. Unpack x as q and r. Inside this body unpack mix(q,y) as h and b. Return mix(mix(h,r),mix(b,mix(q,y))). Use the supplied word display on a word of that many ones, with - for zero. The specification of this client must fix the formula independently of the assignment of slots in your interpreter. Include a replay command.

For - and - expect -. For 101 and 1 expect eleven ones. Deliberately exchange the outer q and r assignments in a separate control and show why these examples do not detect it. Exhibit an input that does detect it.
