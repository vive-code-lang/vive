def model(case,kind,deny):
    n,m,a,b,c,d,mode,same=case
    calls=0;left=[];right=[]
    def allocate():
        nonlocal calls
        i=calls;calls+=1;return i
    def fill(bank,count,base):
        if count and allocate()==deny:return False
        for i in range(count):
            tag=base+i;tag=(tag&3) if same else tag
            attempt=allocate() if kind=="owner" else -2
            if attempt==deny:return False
            bank.append((attempt,16,tag))
        return True
    if not fill(left,n,0) or not fill(right,m,32):
        return (0,0,calls),list(reversed(right))+list(reversed(left)) if kind=="owner" else [],(0,0,0,0)
    if mode==2:
        ok=a<=b<=n and c<=n and b-a<=n-c
        if ok:left[c:c+b-a]=left[a:b]
    else:
        target=right if mode==0 else left
        ok=a<=b<=n and c<=d<=len(target) and b-a==d-c and (mode==0 or a==b or b<=c or d<=a)
        if ok:left[a:b],target[c:d]=target[c:d],left[a:b]
    h=231+int(ok);mask=(1<<64)-1
    for _,_,tag in reversed(left):h=(33*h+tag)&mask
    h=(33*h+999)&mask
    for _,_,tag in reversed(right):h=(33*h+tag)&mask
    return (1,h,calls),list(reversed(left))+list(reversed(right)) if kind=="owner" else [],(1,int(ok),b-a if ok else 0,n+(m if mode==0 else 0))

