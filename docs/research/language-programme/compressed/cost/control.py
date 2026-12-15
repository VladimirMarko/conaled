"""A paper-model cross-check for the pinned addition study. No stack simulation."""

def build(k):
    # Input slots 0 = x, 1 = y. Summaries count x, y, and ordered xy pairs.
    children = [None, None]
    lengths = [1, 1]
    heights = [0, 0]
    counts = [(1, 0, 0), (0, 1, 0)]
    def join(a,b):
        children.append((a,b))
        lengths.append(lengths[a]+lengths[b])
        heights.append(1+max(heights[a],heights[b]))
        x,y,p = counts[a]
        u,v,q = counts[b]
        counts.append((x+u,y+v,p+q+x*v))
        return len(children)-1
    v=join(0,1)
    v=join(v,v)
    for _ in range(k):
        t=v
        for bit in bin(k)[3:]:
            t=join(t,t)
            if bit=='1':
                t=join(t,v)
        a=join(v,0)
        v=join(join(a,a),t)
    def lookup(i):
        if i>=lengths[v]:
            return None,0
        node=v
        n=0
        while node>1:
            n+=1
            l,r=children[node]
            if i<lengths[l]:
                node=l
            else:
                i-=lengths[l]
                node=r
        return 'xy'[node],n
    print(k,len(children),heights[v],sum(x.bit_length() for x in lengths),lengths[v],counts[v])
    return lookup,lengths[v],counts[v]

for k in [0,1,2,3,4,5,16]:
    lookup,n,agg=build(k)
    lens=[4]
    # In an outer step there are k+2 old blocks. Inserted x's have
    # k+1 and k later old blocks respectively.
    y=2
    p=3
    for _ in range(k):
        x=lens[-1]-y
        m=k+2
        p=m*p+m*(m-1)//2*x*y+(2*k+1)*y
        y*=m
        lens.append(m*lens[-1]+2)
    assert n==lens[-1] and agg==(n-y,y,p)
    if k<=5:
        word='xyxy'
        for _ in range(k):
            word=(word+'x')*2+word*k
        assert len(word)==n and lookup(n)[0] is None
        assert all(lookup(i)[0]==a for i,a in enumerate(word))
        continue
    def at(i):
        if i>=n:
            return None
        for old in reversed(lens[:-1]):
            if i<2*(old+1):
                i%=old+1
                if i==old:
                    return 'x'
            else:
                i=(i-2*(old+1))%old
        return 'xyxy'[i]
    prev=lens[-2]
    print('prev',prev)
    for i in [0,1,prev-1,prev,prev+1,2*(prev+1)-2,2*(prev+1)-1,2*(prev+1),2**64,n//2,n-1,n,n+1]:
        print(i,*lookup(i))
        assert lookup(i)[0]==at(i)
