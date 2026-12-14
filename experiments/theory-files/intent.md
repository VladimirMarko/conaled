# Choosing a library edition

State x names a library's usual edition. A borrower supplies v. Zero means no edition, 1 paperback, 2 hardback. A library with no stock (x=0) accepts only 0 and must answer 0. Either stocked library accepts and can supply either format or none. Observe whether an edition is supplied, and separately the precise edition.

Take the other format of the default (none stays none), bind it as x shadowing the default, and resolve v against that alternative. Two interpretations of resolution take the first or last available edition. At x=v=1 expect 1 and 2, both supplied. At x=1,v=0 expect 2 in both. Prove supply agreement on all legal inputs and refute exact agreement. Swap x and v simultaneously under the binder. At x=1,v=1 still expect 1 and 2. Capture of the free x by the new x would yield two hardbacks. At x=1,v=0 expect two paperbacks after swapping under original limits, though running the original on (0,1) must fail. Check substituted supply agreement too.
