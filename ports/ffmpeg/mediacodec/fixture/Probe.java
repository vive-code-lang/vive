package org.vive.ffmpeg.mediacodec;

import android.app.Instrumentation;
import android.os.Bundle;
import android.util.Base64;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.Path;
import org.json.JSONArray;

public class Probe extends Instrumentation {
    private Bundle options;
    private static native int cli(String[] args);
    @Override public void onCreate(Bundle args) { options = args; start(); }
    @Override public void onStart() {
        Bundle result = new Bundle();
        try {
            System.loadLibrary(options.getString("mode"));
            Path dir = getTargetContext().getFilesDir().toPath();
            Files.deleteIfExists(dir.resolve("output"));
            JSONArray json = new JSONArray(new String(Base64.decode(options.getString("argv"), Base64.DEFAULT), StandardCharsets.UTF_8));
            String[] argv = new String[json.length()];
            for (int i = 0; i < argv.length; ++i) {
                String arg = json.getString(i);
                argv[i] = arg.equals("@input") || arg.equals("@output") ? dir.resolve(arg.substring(1)).toString() : arg;
            }
            result.putInt("cli", cli(argv));
            finish(-1, result);
        } catch (Throwable err) {
            result.putString("failure", err.toString());
            finish(0, result);
        }
    }
}
