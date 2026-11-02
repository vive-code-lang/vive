# Borrowed byte suffix

The original standalone scan receives the first 150,000-byte D-10 packet with 28,809 trailing zeros or the 5,986-byte interframe packet with no padding. Each call returns the unchanged borrowed prefix length. The C++ and Rust arms use the original independent eight-byte scan implementations. Qualification includes empty input, targets outside the byte domain and scalar/whole-word boundaries. The historical marked driver also compares each language's reverse-iterator implementation over 64 calls. [Historical counter study](../../../../studies/stdlib/byte_suffix/)
