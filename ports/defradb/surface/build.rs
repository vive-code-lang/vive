fn main() {
    let db = std::env::var("CARGO_MANIFEST_DIR").unwrap();
    println!("cargo:rustc-link-search=native={db}/vive-native");
    println!("cargo:rustc-link-lib=static=vive_surface");
    println!("cargo:rerun-if-changed=vive-native/libvive_surface.a");
}
