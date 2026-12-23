import org.junit.runner.JUnitCore;
import org.junit.runner.Request;
import org.junit.runner.Result;

/** RunMethods Class#method ...: runs single test methods and prints PASS or FAIL with the first line of the failure. */
public final class RunMethods {
	public static void main(final String[] args) throws Exception {
		for (final String arg : args) {
			final String[] cm = arg.split("#");
			final Result r = new JUnitCore().run(Request.method(Class.forName(cm[0]), cm[1]));
			System.out.println((r.wasSuccessful() ? "PASS " : "FAIL ") + cm[1]
					+ (r.wasSuccessful() ? "" : " " + String.valueOf(r.getFailures().get(0).getMessage()).split("\n")[0]
							.substring(0, Math.min(90, String.valueOf(r.getFailures().get(0).getMessage()).length()))));
		}
		System.exit(0);
	}
}
