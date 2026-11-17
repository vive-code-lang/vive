# VVC coding-tree partitioning

`partition.vive` decides which quadtree, binary and ternary splits are available and interprets the signaled split in coding order. The two recursive Surface procedures cover single-tree coding, separate luma/chroma trees, implicit quadtree splits, mode constraints and quantization-group resets. FFmpeg supplies the decoded parameter sets, CABAC bins and the coding-unit parser reached at each leaf.

Run `python3 build.py {stock,vive} --archive ffmpeg.tar.gz --out OUT`. `python3 check.py OUT/stock OUT/vive` compares split masks and mode rules against the original static functions. `make -C OUT/vive SAMPLES=/path/to/fate-samples fate-vvc` compares complete decoded frames against FFmpeg's VVC conformance references.
