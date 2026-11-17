# Audio encoder timestamp queue

AAC, aptX, Vorbis and several external encoders use FFmpeg's shared audio queue to turn input frame timestamps into output packet timestamps. The Surface queue accounts for encoder padding, splits frames across packets, preserves the last timestamp after a drain and reports partial or excess removal. FFmpeg supplies the frame allocation, rational time conversion and log callback.

Run the public queue comparison against two configured FFmpeg builds with `python3 ports/ffmpeg/avcodec/audio_queue/check.py --stock STOCK --checked CHECKED --work /tmp/audio-queue`. The check exercises fractional time bases, missing and decreasing timestamps, allocation failure with outstanding frames, partial frames, delayed packets and a reused empty allocation.
