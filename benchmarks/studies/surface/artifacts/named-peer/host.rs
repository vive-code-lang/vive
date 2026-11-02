
mod array { include!("array.rs"); }
mod stream { include!("stream.rs"); }
#[no_mangle]
pub extern "C" fn rust_split(k:u64, a:u64, e:u64, i:u64, out:&mut u64) -> bool {
    let Some(compatible) = array::evaluate(k,0,a,0,0) else { return false; };
    let Some(action) = stream::evaluate(e,i) else { return false; };
    *out = (compatible << 2) | action;
    true
}

mod compiled { include!("composed.rs"); }
#[no_mangle]
pub extern "C" fn rust_composed(k:u64, a:u64, e:u64, i:u64, out:&mut u64) -> bool {
    if let Some(value) = compiled::evaluate(k,a,e,i) {
        *out = value;
        true
    } else {
        false
    }
}
