// Read Metamath assertion frames, syntax trees and instantiated proof lines using mmj2.
import java.io.*;
import java.nio.charset.StandardCharsets;
import java.nio.file.Files;
import java.nio.file.StandardCopyOption;
import java.util.*;
import mmj.gmff.GMFFManager;
import mmj.lang.*;
import mmj.mmio.Systemizer;
import mmj.pa.SessionStore;
import mmj.verify.*;
import org.json.*;

public class MmExport {
    private final Messages messages = new Messages();
    private final Grammar grammar = new Grammar(
        new String[]{"|-"}, new String[]{"wff"}, false, false, LRParser.class);
    private final VerifyProofs verifier = new VerifyProofs();
    private final SessionStore parserSettings = new SessionStore();
    private final LogicalSystem db;
    private final File parserCache;

    MmExport(File file) throws Exception {
        File dir = file.getParentFile();
        db = new LogicalSystem("|-", "wff", new GMFFManager(dir, messages),
            new BookManager(false, "|-"), new SeqAssigner(), 6000, 200000, null, null);
        Systemizer loader = new Systemizer();
        loader.init(messages, db, 0, null, true, true);
        loader.load(dir, file.getName());
        checkMessages();
        parserCache = new File(dir, "mmj2-parser.json");
        parserSettings.setFile(parserCache);
        grammar.setStore(parserSettings);
        grammar.initializeGrammar(messages, db.getSymTbl(), db.getStmtTbl());
        checkMessages();
    }

    private void checkMessages() {
        if (messages.getErrorMessageCnt() > 0) {
            messages.printErrorMessages(System.err);
            throw new IllegalArgumentException("mmj2 rejected the database or formula");
        }
    }

    // Key each argument by the syntax axiom's metavariable, since mandatory
    // $f order can differ from the order of the printed notation.
    private JSONObject tree(ParseNode node) {
        Stmt s = node.stmt;
        JSONObject j = new JSONObject();
        if (s instanceof VarHyp)
            return j.put("var", ((VarHyp)s).getVar().getId()).put("type", s.getTyp().getId());
        VarHyp[] vars = s.getMandVarHypArray();
        JSONObject args = new JSONObject();
        for (int i = 0; i < vars.length; i++)
            args.put(vars[i].getVar().getId(), tree(node.child[i]));
        return j.put("op", s.getLabel()).put("args", args);
    }

    private JSONObject formula(Formula f, VarHyp[] vars, Assrt context) {
        ParseTree pt = grammar.parseFormula(messages, db.getSymTbl(), db.getStmtTbl(),
            f, vars, context.getSeq(), context);
        checkMessages();
        if (pt == null) throw new IllegalArgumentException("Could not parse " + f);
        ParseNode root = pt.getRoot();
        if (!Arrays.equals(root.convertToFormula().getExpr(), f.getExpr()))
            throw new IllegalArgumentException("Syntax tree does not reproduce the formula in " + context.getLabel());
        return new JSONObject().put("mm", f.toString()).put("tree", tree(root));
    }

    private void saveParserCache() throws IOException {
        if (parserCache.isFile()) return;
        File temporary = File.createTempFile("mmj2-parser-", ".json", parserCache.getParentFile());
        try {
            try (Writer output = new BufferedWriter(new FileWriter(temporary))) {
                parserSettings.load(false).write(output);
            }
            Files.move(temporary.toPath(), parserCache.toPath(), StandardCopyOption.ATOMIC_MOVE);
        } finally {
            Files.deleteIfExists(temporary.toPath());
        }
    }

    private void export(String label, Writer output) throws Exception {
        Assrt s = (Assrt)db.getStmtTbl().get(label);
        if (s == null) throw new IllegalArgumentException("Unknown assertion " + label);
        VarHyp[] mand = Arrays.stream(s.getMandFrame().hypArray)
            .filter(h -> h instanceof VarHyp).toArray(VarHyp[]::new);
        JSONArray hypotheses = new JSONArray(), disjoint = new JSONArray(), vars = new JSONArray();
        for (VarHyp v : mand)
            vars.put(new JSONArray().put(v.getVar().getId()).put(v.getTyp().getId()));
        for (LogHyp h : s.getLogHypArray())
            hypotheses.put(formula(h.getFormula(), mand, s).put("label", h.getLabel()));
        for (DjVars d : s.getMandFrame().djVarsArray)
            disjoint.put(new JSONArray().put(d.getVarLo().getId()).put(d.getVarHi().getId()));
        JSONObject record = new JSONObject().put("label", label).put("variables", vars)
            .put("disjoint", disjoint).put("hypotheses", hypotheses)
            .put("assertion", formula(s.getFormula(), mand, s))
            .put("kind", s instanceof Theorem ? "$p" : "$a");
        if (!(s instanceof Theorem)) {
            record.write(output);
            return;
        }
        Theorem th = (Theorem)s;
        VerifyException err = verifier.verifyOneProof(th);
        if (err != null) throw err;
        List<VarHyp> all = new ArrayList<>(Arrays.asList(mand));
        for (Hyp h : th.getOptFrame().hypArray)
            if (h instanceof VarHyp) all.add((VarHyp)h);
        VarHyp[] local = all.toArray(new VarHyp[0]);
        Arrays.sort(local, Comparator.comparingInt(VarHyp::getSeq));

        // Write one proof line at a time. A long proof can have many large
        // instantiated formulas and syntax trees even with compressed input.
        String header = record.toString();
        output.write(header, 0, header.length() - 1);
        output.write(",\"steps\":[");
        if (th.getProof().length == 1 && th.getProof()[0].stmt instanceof LogHyp) {
            LogHyp h = (LogHyp)th.getProof()[0].stmt;
            formula(h.getFormula(), local, th).put("id", "qed")
                .put("rule", h.getLabel()).put("premises", new JSONArray()).put("hyp", true)
                .write(output);
        } else {
            boolean first = true;
            for (ProofDerivationStepEntry p : verifier.getProofDerivationSteps(th, true,
                    HypsOrder.Correct, s.getTyp())) {
                if (!first) output.write(',');
                formula(p.formula, local, th).put("id", p.step)
                    .put("rule", p.refLabel).put("premises", new JSONArray(p.hypStep))
                    .put("hyp", p.isHyp).write(output);
                first = false;
            }
        }
        output.write("]}");
    }

    public static void main(String[] args) throws Exception {
        // The LR parser writes progress characters while constructing its table.
        // Keep the export stream valid JSON Lines.
        BufferedWriter output = new BufferedWriter(
            new OutputStreamWriter(new FileOutputStream(FileDescriptor.out), StandardCharsets.UTF_8));
        System.setOut(new PrintStream(new OutputStream() {
            @Override public void write(int ignored) {}
        }));
        MmExport e = new MmExport(new File(args[0]).getCanonicalFile());
        if (args.length > 1 && args[1].equals("--all")) {
            e.verifier.verifyAllProofs(e.messages, e.db.getStmtTbl());
            e.checkMessages();
            System.err.println("mmj2 verified every proof.");
        }
        BufferedReader labels = new BufferedReader(new InputStreamReader(System.in, StandardCharsets.UTF_8));
        boolean exported = false;
        for (String label; (label = labels.readLine()) != null;) {
            e.export(label, output);
            output.newLine();
            output.flush();
            exported = true;
        }
        if (exported) e.saveParserCache();
    }
}
