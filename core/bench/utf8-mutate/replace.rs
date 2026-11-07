use std::io::{self,BufRead};
use std::panic::{catch_unwind,AssertUnwindSafe};

struct Alloc { attempts:usize, deny:usize }
impl Alloc {
    fn take(&mut self)->bool {let at=self.attempts;self.attempts+=1;at!=self.deny}
    fn owned(&mut self,raw:&[u8])->Option<String> {
        let s=std::str::from_utf8(raw).ok()?;
        if !s.is_empty() && !self.take() {return None;}
        Some(s.to_owned())
    }
    fn reserve(&mut self,s:&mut String,add:usize,exact:bool)->bool {
        let Some(need)=s.len().checked_add(add) else {return false;};
        if need>isize::MAX as usize {return false;}
        let current=s.capacity();if need<=current {return true;}
        let capacity=if exact{need}else{need.max(current*2).max(8)};
        if capacity>isize::MAX as usize{return false;}
        if capacity.div_ceil(8)>current.div_ceil(8) && !self.take(){return false;}
        if exact{s.reserve_exact(add);}else{s.reserve(add);}
        assert_eq!(s.capacity(),capacity);true
    }
}

fn edit(a:&mut Alloc,raw:&[u8],donor:&[u8],args:[usize;6])->Option<Vec<u8>> {
    let [extra,first,stop,from,limit,insert]=args;
    let mut dest=a.owned(raw)?;
    if !a.reserve(&mut dest,extra,true){return None;}
    let source=a.owned(donor)?;
    let (tag,part)=match source.get(from..limit) {
        None=>(1u64,""),
        Some(part)=>{
            let end=if insert==1{first}else{stop};
            let valid=first<=end && dest.is_char_boundary(first) && dest.is_char_boundary(end);
            let apply=|text:&mut String| if insert==1{text.insert_str(first,part)}else{text.replace_range(first..end,part)};
            if !valid{assert!(catch_unwind(AssertUnwindSafe(||apply(&mut dest))).is_err());(2,part)}
            else if !a.reserve(&mut dest,part.len().saturating_sub(end-first),false){(2,part)}
            else{apply(&mut dest);(0,part)}
        },
    };
    let mut frame=Vec::new();
    for v in [tag,dest.len() as u64,dest.capacity() as u64,source.len() as u64,part.len() as u64]{frame.extend_from_slice(&v.to_le_bytes());}
    frame.extend_from_slice(dest.as_bytes());frame.extend_from_slice(source.as_bytes());frame.extend_from_slice(part.as_bytes());
    Some(frame)
}
fn bytes(s:&str)->Vec<u8>{if s=="-"{vec![]}else{s.as_bytes().chunks_exact(2).map(|p|u8::from_str_radix(std::str::from_utf8(p).unwrap(),16).unwrap()).collect()}}
fn main(){
    std::panic::set_hook(Box::new(|_|{}));
    for line in io::stdin().lock().lines(){
        let line=line.unwrap();let f:Vec<_>=line.split_whitespace().collect();
        let args:[usize;6]=f[..6].iter().map(|x|x.parse().unwrap()).collect::<Vec<_>>().try_into().unwrap();
        let mut a=Alloc{attempts:0,deny:f[6].parse().unwrap()};
        match edit(&mut a,&bytes(f[7]),&bytes(f[8]),args){
            None=>println!("0 {}",a.attempts),
            Some(frame)=>{print!("1 {} ",a.attempts);for byte in frame{print!("{byte:02x}");}println!();}
        }
    }
}
