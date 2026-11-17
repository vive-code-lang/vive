/* SPDX-License-Identifier: LGPL-2.1-or-later */
package org.vive.ffmpeg.content;

import android.app.Instrumentation;
import android.content.Context;
import android.os.Bundle;
import java.nio.file.Files;
import java.nio.file.Path;
import java.util.Arrays;

public class Probe extends Instrumentation {
    private Bundle args;
    private static native String observe(Context context, String operation, String directory);

    @Override public void onCreate(Bundle arguments) { args = arguments; start(); }

    @Override public void onStart() {
        Bundle result = new Bundle();
        try {
            String operation = args.getString("operation");
            System.loadLibrary(args.getString("mode"));
            Context context = getTargetContext().getApplicationContext();
            Path directory = context.getFilesDir().toPath();
            byte[] input = new byte[9157];
            for (int i = 0; i < input.length; i++) input[i] = (byte)(i * 7 + 11);
            Files.write(directory.resolve("source"), input);
            Files.deleteIfExists(directory.resolve("sink"));
            Files.deleteIfExists(directory.resolve("output"));
            org.vive.ffmpeg.content.Files.requests.clear();
            String trace = observe(context, operation, directory.toString());
            if (operation.startsWith("cli")) {
                Path out = directory.resolve(operation.equals("cli-read") ? "output" : "sink");
                if (!Arrays.equals(input, Files.readAllBytes(out)))
                    throw new AssertionError("CLI did not copy the complete payload");
            } else if (!Arrays.equals(new byte[] { 85, 0, -1 },Files.readAllBytes(directory.resolve("sink")))) {
                throw new AssertionError("provider write bytes differ");
            }
            result.putString("trace",trace+" requests="+org.vive.ffmpeg.content.Files.requests);
            finish(-1,result);
        } catch (Throwable failure) {
            result.putString("failure",failure.toString());
            finish(0,result);
        }
    }
}
