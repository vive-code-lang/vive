# Scaler startup

`startup.vive` builds the common scaler callback table. Source and destination depth select one horizontal row function for luma and chroma. Pixel descriptors and range metadata determine whether to install range conversion, fast bilinear rows and chroma scaling. Platform initialization follows the portable table. When checked input conversion is enabled, its format readers are installed last.

`swscale_startup.h` connects those decisions to FFmpeg’s private callback slots. Coefficient calculation and row arithmetic belong to the range and registered scaler modules. The registered horizontal callbacks read one row of coefficients per output pixel, including when FFmpeg invokes a row with a null context.

Compare two independently built FFmpeg libraries with `python3 ports/ffmpeg/swscale/startup/check.py --stock STOCK_BUILD --vive CHECKED_BUILD --link CHECKED_LIBS`. The probe exercises actual selected row callbacks and public `sws_scale_frame` output under portable, forced and native CPU dispatch. The upstream `checkasm --test=sw_scale` and `--test=sw_range_convert` suites exercise additional filter shapes and native profiles.
