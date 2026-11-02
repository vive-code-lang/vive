use db::index::vector::engine::{diskann::codec, ivf};
use db::index::vector::quantize::{ProductQuantizer, Quantizer, CODEBOOK_SIZE};
use defra_core::vector::Metric;
use std::{collections::BTreeMap, env, ffi::{c_char,c_void,CString}, fs, hint::black_box, mem::size_of_val, time::Instant};
type Matrix = unsafe extern "C" fn(*const u8,usize,*const u8,usize,*mut u8,usize,u64,u64)->bool;
type Cpp = unsafe extern "C" fn(*const f32,*const f32,*mut f32,usize,usize);
#[link(name="dl")]
unsafe extern "C" { fn dlopen(path:*const c_char,mode:i32)->*mut c_void; fn dlsym(h:*mut c_void,key:*const c_char)->*mut c_void; }
fn symbol(file:&str,key:&str)->*mut c_void{
    let name=CString::new(file).unwrap();let key=CString::new(key).unwrap();
    unsafe{ let h=dlopen(name.as_ptr(),2);assert!(!h.is_null());let p=dlsym(h,key.as_ptr());assert!(!p.is_null());p }
}
fn load(path:&str)->(ProductQuantizer,Vec<Vec<f32>>) {
    let bytes=fs::read(path).unwrap();let mut s=bytes.as_slice();let mut books=BTreeMap::new();let mut dim=0;let mut queries=vec![];
    while !s.is_empty() {
        let tag=s[0];let kn=u32::from_le_bytes(s[1..5].try_into().unwrap())as usize;let vn=u32::from_le_bytes(s[5..9].try_into().unwrap())as usize;
        let key=&s[9..9+kn];let val=&s[9+kn..9+kn+vn];s=&s[9+kn+vn..];
        match tag {
            codec::TRAINED=>dim=codec::decode_trained(val).unwrap().dimensions as usize,
            codec::CODEBOOK=>{books.insert(u32::from_be_bytes(key.try_into().unwrap()),ivf::decode_centroids(val).unwrap());},
            3=>queries.push(Metric::Cosine.prepare(&ivf::decode_vector(val).unwrap())),
            _=>{}
        }
    }
    (ProductQuantizer::from_books(dim,books.into_values().collect()).unwrap(),queries)
}
fn table(pq:&ProductQuantizer,q:&[f32],mut apply:impl FnMut(&[f32],&[f32],&mut[f32],usize))->Vec<f32>{
    let mut values=vec![0.0;pq.m()*CODEBOOK_SIZE];
    for (row,(out,book)) in values.chunks_mut(CODEBOOK_SIZE).zip(pq.books()).enumerate() {
        let d=book.dimensions;
        let Some(part)=q.get(row*d..(row+1)*d) else {continue};
        let used=out.len().min(book.k);let (written,absent)=out.split_at_mut(used);
        apply(part,&book.values[..used*d],written,d);
        absent.fill(f32::INFINITY);
    }
    values
}
#[inline(never)]
fn rust_matrix(point:&[f32],matrix:&[f32],out:&mut[f32],width:usize){
    for (r,value) in out.iter_mut().enumerate() {
        let mut sum=0.0f64;
        for (&p,&m) in point.iter().zip(&matrix[r*width..(r+1)*width]) {
            let delta=f64::from(p)-f64::from(m);sum+=delta*delta;
        }
        *value=sum as f32;
    }
}
fn main(){
    let a:Vec<_>=env::args().collect();let(pq,queries)=load(&a[1]);
    let mat:Matrix=unsafe{std::mem::transmute(symbol(&a[2],"vive_distances"))};
    let cpp:Cpp=unsafe{std::mem::transmute(symbol(&a[3],"cpp_matrix"))};
    let checked=|point:&[f32],matrix:&[f32],out:&mut[f32],width:usize|unsafe{
        mat(point.as_ptr().cast(),size_of_val(point),matrix.as_ptr().cast(),size_of_val(matrix),
            out.as_mut_ptr().cast(),size_of_val(out),width as u64,out.len()as u64)
    };
    let native=|point:&[f32],matrix:&[f32],out:&mut[f32],width:usize|{
        assert!(checked(point,matrix,out,width));
    };
    let cxx=|point:&[f32],matrix:&[f32],out:&mut[f32],width:usize|unsafe{cpp(point.as_ptr(),matrix.as_ptr(),out.as_mut_ptr(),width,out.len())};
    if a[4]=="special" {
        use db::index::vector::quantize::Centroids;
        let words:[u32;20]=[0,0x80000000,1,0x80000001,0x007fffff,0x00800000,0x33800000,0x3f800000,
            0x3f800001,0xbf800000,0x7f7fffff,0xff7fffff,0x7f800000,0xff800000,0x7fc00001,0xffc04567,
            0x7f800012,0xff812345,0x4b800001,0xcb800001];
        let mut state=83034523u64;
        let mut word=||{state=state.wrapping_mul(6364136223846793005).wrapping_add(1);let u=(state>>32)as u32;
            f32::from_bits(if u%4==0 {u} else {words[(u as usize)%words.len()]})};
        for width in [0,1,2,3,4,5,8,16,32] {
            let(mut count,mut payload,mut finite,mut refused)=(0,0,0,0);
            for _ in 0..150 {
                let centers=Centroids{k:93,dimensions:width,values:(0..93*width).map(|_|word()).collect()};
                let p=ProductQuantizer::from_books(width,vec![centers]).unwrap();
                let q:Vec<f32>=(0..width).map(|_|word()).collect();
                let baseline=p.distance_table(&q);
                let mut accepted=true;
                let scores=table(&p,&q,|point,matrix,out,width|{
                    accepted=checked(point,matrix,out,width);
                });
                if !accepted {
                    refused+=1;
                    continue;
                }
                for (x,y) in scores.into_iter().zip(&baseline).take(93) {
                    count+=1;
                    if x.to_bits()!=y.to_bits(){if x.is_nan()&&y.is_nan(){payload+=1}else{finite+=1}}
                }
            }
            println!("{width} {count} {finite} {payload} {refused}");
        }
        return;
    }
    if a[4]=="grade" {
        let mut n=0;
        for query in &queries {
            for len in [query.len(),0,1,2,7,query.len()-1] {
                let q=&query[..len];let want=pq.distance_table(q);
                for got in [table(&pq,q,native),table(&pq,q,rust_matrix),table(&pq,q,cxx)] {
                    assert!(got.iter().zip(&want).all(|(x,y)|x.to_bits()==y.to_bits()));n+=got.len();
                }
            }
        }
        println!("{n} table entries, {} queries, {} books, {} dimensions",queries.len(),pq.m(),pq.dimensions());return;
    }
    let reps=a[5].parse::<usize>().unwrap();let start=Instant::now();let mut bits=0u64;
    for _ in 0..reps {
        for q in &queries {
            let q=black_box(q);let values=black_box(match a[4].as_str(){
                "stock"=>pq.distance_table(q),"vive"=>table(&pq,q,native),"rust"=>table(&pq,q,rust_matrix),"cpp"=>table(&pq,q,cxx),_=>panic!()
            });
            bits=bits.wrapping_add(values[0].to_bits()as u64);
        }
    }
    println!("{} {} {}",start.elapsed().as_nanos(),reps*queries.len(),bits);
}
