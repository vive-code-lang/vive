use std::io::{self,BufRead};

struct Item {
    id:u64,
    box_:Box<[u64]>,
}
fn item(id:u64,same:bool)->Item {
    let tag=if same {id&3} else {id};
    Item{id,box_:vec![tag,tag^90].into_boxed_slice()}
}
fn digest(mut h:u64,left:&[u64],right:&[u64])->u64 {
    for x in left.iter().rev(){h=h.wrapping_mul(33).wrapping_add(*x);}
    h=h.wrapping_mul(33).wrapping_add(999);
    for x in right.iter().rev(){h=h.wrapping_mul(33).wrapping_add(*x);}
    h
}
fn trial(a:&[u64])->(bool,u64) {
    let (n,m,i,j,k,l,mode,same)=(a[0] as usize,a[1] as usize,a[2] as usize,a[3] as usize,
        a[4] as usize,a[5] as usize,a[6],a[7]!=0);
    let mut left:Vec<_>=(0..n).map(|id|item(id as u64,same)).collect();
    let mut right:Vec<_>=(0..m).map(|id|item(32+id as u64,same)).collect();
    if mode==2 {
        let mut words:Vec<_>=left.iter().map(|v|v.box_[0]).collect();
        let other:Vec<_>=right.iter().map(|v|v.box_[0]).collect();
        let ok=i<=j && j<=n && k<=n && j-i<=n-k;
        if ok {words.copy_within(i..j,k);}
        return (ok,digest(231+u64::from(ok),&words,&other));
    }
    let original:Vec<_>=left.iter().chain(&right).map(|v|(v.id,v.box_.as_ptr())).collect();
    let valid=i<=j && j<=n && k<=l && l<=(if mode==0 {m} else {n}) && j-i==l-k;
    let ok=valid && (mode==0 || j==i || j<=k || l<=i);
    if ok {
        if mode==0 {left[i..j].swap_with_slice(&mut right[k..l]);}
        else if j<=k {
            let (lo,hi)=left.split_at_mut(k);
            lo[i..j].swap_with_slice(&mut hi[..l-k]);
        } else if l<=i {
            let (lo,hi)=left.split_at_mut(i);
            hi[..j-i].swap_with_slice(&mut lo[k..l]);
        }
    }
    for value in left.iter().chain(&right) {
        assert_eq!(value.box_.as_ptr(),original.iter().find(|(id,_)|*id==value.id).unwrap().1);
    }
    let lhs:Vec<_>=left.iter().map(|v|v.box_[0]).collect();
    let rhs:Vec<_>=right.iter().map(|v|v.box_[0]).collect();
    (ok,digest(231+u64::from(ok),&lhs,&rhs))
}
fn main(){
    for line in io::stdin().lock().lines(){
        let args:Vec<_>=line.unwrap().split_whitespace().map(|v|v.parse::<u64>().unwrap()).collect();
        let (ok,result)=trial(&args);
        println!("{} {}",u8::from(ok),result);
    }
}
