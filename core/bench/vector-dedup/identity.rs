#![forbid(unsafe_code)]
use std::cell::RefCell;
use std::io::{self,BufRead};

thread_local! { static DROPS:RefCell<Vec<usize>>=const {RefCell::new(Vec::new())}; }
struct Item { index:usize, words:Box<[u64;2]> }
impl PartialEq for Item {
    fn eq(&self,other:&Self)->bool { self.words==other.words }
}
impl Eq for Item {}
impl Drop for Item {
    fn drop(&mut self) { DROPS.with_borrow_mut(|v|v.push(self.index)); }
}

fn main() {
    for line in io::stdin().lock().lines() {
        let line=line.unwrap();
        let hex=line.split_whitespace().next().unwrap();
        let mut items=Vec::new();
        let mut addresses=Vec::new();
        if hex!="-" {
            for start in (0..hex.len()).step_by(2) {
                let value=u8::from_str_radix(&hex[start..start+2],16).unwrap() as u64;
                let x=Item{index:start/2,words:Box::new([value,value^90])};
                addresses.push(std::ptr::from_ref(x.words.as_ref()));
                items.push(x);
            }
        }
        let original=items.as_ptr();
        let cap=items.capacity();
        items.dedup();
        assert_eq!((items.as_ptr(),items.capacity()),(original,cap));
        for (i,x) in items.iter().enumerate() {
            assert_eq!(addresses[x.index],std::ptr::from_ref(x.words.as_ref()));
            print!("{}{}",if i==0{""}else{" "},x.index);
        }
        while items.pop().is_some() {}
        print!("|");
        DROPS.with_borrow_mut(|v|for (i,index) in v.drain(..).enumerate(){
            print!("{}{index}",if i==0{""}else{" "});
        });
        println!();
    }
}
