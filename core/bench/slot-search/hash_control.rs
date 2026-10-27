#[path = "../owned-collections/word_hash.rs"]
mod word_hash;
use std::hash::Hasher;
use word_hash::WordHash;
extern "C" { fn cpp_map_hash(key: u64) -> u64; }
fn main() {
    for key in (0..65536).map(|i| i*2654435761+109).chain([0,1,u64::MAX]) {
        let mut h=WordHash::default();
        h.write_u64(key);
        assert_eq!(h.finish(),unsafe {cpp_map_hash(key)});
    }
    println!("65539 C++ and Rust hash outputs agree");
}
