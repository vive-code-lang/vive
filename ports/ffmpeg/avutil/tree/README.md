# AVTree

`tree.vive` implements the AVL tree behind FFmpeg's public `av_tree_*` API. It maintains balance during insertion and removal, follows the caller's ordering callback, and prunes range enumeration with the caller's range predicate. The caller supplies a spare node for insertion and receives the detached node after removal. The C adapter exposes FFmpeg's node fields and invokes its callbacks.

`python3 ports/ffmpeg/avutil/tree/check.py BUILD` compares the registered stock and Surface implementations through the public API, including returned node identity, predecessor and successor writes, callback counts, and traversal order. It also runs FFmpeg's original 10,000-step randomized AVL test on each build. The cache URL protocol uses the same API for its seek index.
