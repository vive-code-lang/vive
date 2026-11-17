# IAMF stream-group objects

FFmpeg uses these public libavutil objects to describe Immersive Audio Model and Formats (IAMF) audio elements, mix presentations, and timed mixing parameters. Enable the checked implementation with --enable-libvive-iamf-objects.

An audio element owns its layers and their demixing matrices. A mix presentation owns a list of submixes, each with its own elements, layouts, and optional parameter definitions. Surface grows those lists, installs each child's native class and option defaults, and releases all owned objects. When a list grows but allocating its new child fails, FFmpeg retains the larger allocation and leaves its public element count alone.

A parameter definition uses one allocation for its header and aligned inline subblocks. The C adapter supplies the offset, stride, and AVClass for each native subblock type. Surface checks the allocation size, initializes the parent and sets the class of every subblock. Inline subblocks start zeroed. The parent receives its declared AVOption defaults.

The adapter retains FFmpeg's static AVClass and AVOption registration tables, native field layouts, allocator, and public signatures. Surface implements the class cursor and child traversal rules used by AVOptions. The listed-class callbacks visit their entries in order. FFmpeg 8.1.1’s single-class callbacks return their class only when given a nonzero cursor.
