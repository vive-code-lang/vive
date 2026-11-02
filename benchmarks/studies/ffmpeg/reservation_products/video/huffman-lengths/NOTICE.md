# Source and licensing

The FFmpeg context in `frame.patch` comes from upstream FFmpeg revision `239f2c733de417201d7ad3b3b8b0d9b63285b2b1` and the R57 native frame changes at `ebf14b62e256f90189ccb181a09a9480941f70b7`. The R58 length planner at `34f7462a8b731617df93b7176b4d419c9c9dcc27` translates FFmpeg's Huffman table construction and retains its LGPL-2.1-or-later notice. The scoped source delta also restores its three Core standard-library dependencies. [FFmpeg LGPL license](../../../../../../ports/ffmpeg/upstream/licenses/COPYING.LGPLv2.1)

The pixel generator and nested clock scopes reproduce the original R57 frame-profile operators. The remaining benchmark integration uses the Vive project license. [Project license](../../../../../../LICENSE)
