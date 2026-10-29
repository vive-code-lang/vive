use std::{collections::HashMap,io::{self,BufRead}};

fn main() {
    for line in io::stdin().lock().lines() {
        let args:Vec<u64>=line.unwrap().split_whitespace().map(|x|x.parse().unwrap()).collect();
        let [cap,n,salt,limit,mode,change]=args[..] else {panic!()};
        let mut map:HashMap<u64,Box<[u64;2]>>=HashMap::with_capacity(cap as usize);
        let mut address=Vec::new();
        for id in 0..n {
            let key=(id<<6)|salt;
            let value=Box::new([id^256,(id^256)^90]);
            address.push(value.as_ptr() as usize);
            assert!(map.insert(key,value).is_none());
        }
        let mut visited=Vec::new();
        let mut visit=|key:Option<u64>,v:&mut Box<[u64;2]>| {
            let id=v[0]^256;
            assert!(id<n && !visited.contains(&id));
            if let Some(key)=key {assert_eq!(key,(id<<6)|salt);}
            assert_eq!(v[1],v[0]^90);
            assert_eq!(v.as_ptr() as usize,address[id as usize]);
            let changed=[id^512,(id^512)^90];
            if change==1 {**v=changed;assert_eq!(v.as_ptr() as usize,address[id as usize]);}
            if change==2 {*v=Box::new(changed);assert_ne!(v.as_ptr() as usize,address[id as usize]);}
            visited.push(id);
        };
        if mode==0 {
            let mut it=map.iter_mut();
            for seen in 0..limit {
                assert_eq!(it.len(),(n-seen) as usize);
                let Some((&key,value))=it.next() else {break};
                visit(Some(key),value);
            }
        } else {
            let mut it=map.values_mut();
            for seen in 0..limit {
                assert_eq!(it.len(),(n-seen) as usize);
                let Some(value)=it.next() else {break};
                visit(None,value);
            }
        }
        print!("{}",visited.len());
        for id in &visited {print!(" {id}");}
        print!(" |");
        for id in 0..n {let v=&map[&((id<<6)|salt)];assert_eq!(v[1],v[0]^90);print!(" {}",v[0]);}
        println!();
    }
}
