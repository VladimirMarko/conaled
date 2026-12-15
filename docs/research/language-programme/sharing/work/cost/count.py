# Independent straight-line transcription of Append / pair / comp / first / second, no Lean.
def comp(g,f):
    global visits
    visits += len(f)
    return f+g
def first(f): return 'P'+comp('O',f)
def second(g): return comp('W',comp(first(g),'W'))
def pair(f,g): return comp(first(f),comp(second(g),'D'))
def term(t):
    match t:
        case 'var',0: return 'S'
        case 'var',i: return comp(term(('var',i-1)),'F')
        case 'x',i: return comp('F',term(('var',i)))
        case 'y',i: return comp('S',term(('var',i)))
        case 'op',f,g: return comp('*',pair(term(f),term(g)))
        case 'let',p,b: return comp(term(b),pair('',term(p)))
        case 'twice',p: return comp('*',term(('let',p,('varpair',))))
        case 'varpair',: return pair('S','S')
def execute(t,a=2,b=3):
    global visits
    visits=0
    program=term(t)
    x=(None,(a,b))
    stack=['tail']
    peak=0
    cost=0
    for i in program:
        match i:
            case 'S': x=x[1]
            case 'F': x=x[0]
            case 'P': x,y=x; stack.append(y); peak=max(peak,len(stack)-1)
            case 'O': x=(x,stack.pop())
            case 'D': x=(x,x)
            case 'W': x=x[1],x[0]
            case '*': cost+=x[0]; x=sum(x)
    assert stack==['tail']
    return x,program.count('*'),len(program),visits,peak,cost
def op(f,g): return ('op',f,g)
var=('var',0)
x=('x',0)
y=('y',0)
def loop(k,p,b,share):
    q=('twice',p) if share else op(p,p)
    for _ in range(k):
        q=('let',q,b(var)) if share else b(q)
    return q
def dup(k,share):
    return loop(k,x,lambda t:op(t,t),share)
def nested(k,share):
    def inner(t):
        return loop(k,op(t,('x',int(share))),lambda u:op(u,('var',1) if share else t),share)
    return loop(k,op(x,y),inner,share)
print('case k share length calls instructions visits stack append')
for example in [dup,nested]:
    for k in range(5):
        for share in [False,True]:
            result=execute(example(k,share))
            print(example.__name__,k,share,*result)
            if not share: old=result
            else:
                assert old[0]==result[0]
                if example==dup:
                    assert result[1:]==(1+k,19+17*k,58+116*k+34*k*(k-1),1+k,2*(2**(k+1)-1))
                    assert old[1:3]==(2**(k+1)-1,10*2**(k+1)-8)
                else:
                    assert result[1:3]==(2+k*(k+2),29+k*(36+18*k))
